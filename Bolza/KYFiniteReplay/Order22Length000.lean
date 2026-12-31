/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22LengthInputs
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block000

/-! Apply the checked length polynomial for block 000 to order-22
replay slot 13. The coefficient membership uses the replay intervals. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Length000

open Order22LengthInputs
open Order22BlockInputs (centerIndex center_grid)
open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.IntegratedChart.LengthBlockEnclosure (LengthBound)
open PaperSkeleton.IntegratedChart.LengthTaylor
open PaperSkeleton.IntegratedChart.LengthTaylor.Certificate

def slot : Slot := ⟨13, by decide +kernel⟩

private theorem lookup : Order22Data.data.blocks[slot.val]? = some (blockAt slot) :=
  Array.getElem?_eq_getElem slot.isLt

theorem center_indices : ∀ j, centerIndex (blockAt slot) j = 0 := by
  decide +kernel

/-- The evaluated Taylor estimate at replay slot 13. -/
theorem taylor : TaylorBound slot := by
  intro ξ l hξ hNear hl tR gR ht hg
  have hNear' (j : Fin 3) : Ne (![Block000.c 0, Block000.c 0, Block000.c 0] j)
      Block000.rd (ξ j) (l j) := by
    have hj := hNear j
    change Ne (((2795 + 130 * (centerIndex (blockAt slot) j : ℤ)) * 2 ^ 40 + 500) / 1000)
      (65 * 2 ^ 40 / 1000) (ξ j) (l j) at hj
    rw [center_indices j] at hj
    fin_cases j <;> exact hj
  exact Block000.block_q hξ hNear' hl ht hg

/-- One uniform length bound on the actual block at replay slot 13. -/
theorem length_bound (Q : Rule 23)
    (hFit : List.Forall₂ (fun t i => Fit t (Q.nodes i) (Q.weights i)) leg
      (List.ofFn fun i : Fin 23 => i)) : LengthBound (blockAt slot) Q := by
  have grid := center_grid lookup
  have hEval (x : Fin 3 → ℝ) :
      Analytic.eval (co (coefficients slot.val)) x = qv x (coefficients slot.val) / 2 ^ 40 := by
    change Analytic.eval (co q000) x = qv x q000 / 2 ^ 40
    exact eval_co _ _ _ _ _ _ _ _ _ _ x
  exact hQ_of_check Q (σ := Equiv.refl _) hFit ps_eq dat_ok jB_le _ _
    (fun j => (grid j).1) (fun j => (grid j).2) (coefficients_mem slot) hEval taylor

theorem gauss_length_bound : ∃ σ : Equiv.Perm (Fin 23),
    LengthBound (blockAt slot)
      (LiteralRows.reorder (KYBall.KYNativeZLegendre.gauss 23 (by decide)) (Fin.revPerm.trans σ)) := by
  obtain ⟨σ, hFit⟩ := exists_fitted_rule
  exact ⟨σ, length_bound _ hFit⟩

end Bolza.KYFiniteReplay.Order22Length000

#print axioms Bolza.KYFiniteReplay.Order22Length000.center_indices
#print axioms Bolza.KYFiniteReplay.Order22Length000.taylor
#print axioms Bolza.KYFiniteReplay.Order22Length000.length_bound
#print axioms Bolza.KYFiniteReplay.Order22Length000.gauss_length_bound
