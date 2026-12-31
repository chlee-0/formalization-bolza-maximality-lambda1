/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22BlockInputs
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate
import Bolza.KYBall.KYLegendreLiteral23

/-! Bind the length rows to the
order-22 replay blocks and to the certified order-23 rule. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22LengthInputs

open Analytic (Block eval)
open Basic (Interval)
open KYBall.KYNativeZQuadrature (Rule)
open KYBall.KYNativeZLegendre (gauss)
open PaperSkeleton.IntegratedChart.LengthBlockEnclosure (LengthBound)
open PaperSkeleton.IntegratedChart.LengthTaylor
open PaperSkeleton.IntegratedChart.LengthTaylor.Certificate
open Order22BlockInputs (centerIndex center_grid)

abbrev Slot := Fin Order22Data.data.blocks.size

def blockAt (i : Slot) : Block := Order22Data.data.blocks[i.val]

/-- The length rows, in replay slot order. -/
def coefficients (i : Nat) : List ℤ :=
  (#[q222, q122, q112, q111, q012, q113, q011, q002,
     q013, q114, q001, q003, q014, q000, q004, q005][i]?).getD []

private theorem coefficients_rat (i : Slot) (j : Fin 10) :
    let I := (blockAt i).q j
    let x : ℚ := ((coefficients i.val).getD j.val 0 : ℚ) / 2 ^ 40
    I.lo ≤ x ∧ x ≤ I.hi := by
  revert i j
  decide +kernel

/-- The checked Taylor polynomial coefficients belong to the stored intervals. -/
theorem coefficients_mem (i : Slot) (j : Fin 10) :
    ((blockAt i).q j).contains (co (coefficients i.val) j) := by
  obtain ⟨lo, hi⟩ := coefficients_rat i j
  unfold Interval.contains co
  constructor
  · exact_mod_cast lo
  · exact_mod_cast hi

private theorem eval_coefficients (i : Slot) (x : Fin 3 → ℝ) :
    eval (co (coefficients i.val)) x = qv x (coefficients i.val) / 2 ^ 40 := by
  change Fin 16 at i
  fin_cases i <;> exact eval_co _ _ _ _ _ _ _ _ _ _ x

/-- The remaining integer Taylor estimate for a replay slot.
The analytic node and reference-value enclosures come from the shared table. -/
def TaylorBound (i : Slot) : Prop :=
  let B := blockAt i
  let k := centerIndex B
  ∀ {ξ l : Fin 3 → ℝ}, (∀ j, |ξ j| ≤ 1) →
    (∀ j, Ne (((2795 + 130 * (k j : ℤ)) * 2 ^ 40 + 500) / 1000)
      (65 * 2 ^ 40 / 1000) (ξ j) (l j)) →
    (∀ j, |l j| ≤ 4) → ∀ {tR gR},
    TabOk (dat.map fun t => (t.1, t.2.1)) tR →
    List.Forall₂ (List.Forall₂ Nd.ok) (dat.map fun t => t.2.2.1) gR →
    total l tR gR ≤ (qv ξ (coefficients i.val) - ((1099513 - jB : ℤ) : ℝ)) / 2 ^ 40

/-- Derive the length bound for every replay lookup from the slot estimates. -/
theorem lengthBounds (Q : Rule 23)
    (hFit : List.Forall₂ (fun t i => Fit t (Q.nodes i) (Q.weights i)) leg
      (List.ofFn fun i : Fin 23 => i))
    (checks : ∀ i : Slot, TaylorBound i)
    {i : Nat} {B : Block} (hB : Order22Data.data.blocks[i]? = some B) : LengthBound B Q := by
  by_cases hi : i < Order22Data.data.blocks.size
  · let slot : Slot := ⟨i, hi⟩
    have he : Order22Data.data.blocks[i] = B :=
      Option.some.inj (by simpa only [Array.getElem?_eq_getElem hi] using hB)
    change blockAt slot = B at he
    subst B
    have grid := center_grid hB
    exact hQ_of_check Q (σ := Equiv.refl _) hFit ps_eq dat_ok jB_le
      (blockAt slot) (centerIndex (blockAt slot)) (fun j => (grid j).1)
      (fun j => (grid j).2) (coefficients_mem slot) (eval_coefficients slot) (checks slot)
  · simp [hi] at hB

/-- The Gauss rule whose own order agrees with the shared certificate rows. -/
theorem exists_fitted_rule : ∃ (σ : Equiv.Perm (Fin 23)),
    let Q := LiteralRows.reorder (gauss 23 (by decide)) (Fin.revPerm.trans σ)
    List.Forall₂ (fun t i => Fit t (Q.nodes i) (Q.weights i)) leg
      (List.ofFn fun i : Fin 23 => i) := by
  obtain ⟨σ, hσ⟩ := KYBall.KYLegendreLiteral23.ordered
  refine ⟨σ, ?_⟩
  rw [leg_eq]
  exact LiteralRows.fit_reordered_gauss hσ

end Bolza.KYFiniteReplay.Order22LengthInputs

#print axioms Bolza.KYFiniteReplay.Order22LengthInputs.coefficients_mem
#print axioms Bolza.KYFiniteReplay.Order22LengthInputs.lengthBounds
#print axioms Bolza.KYFiniteReplay.Order22LengthInputs.exists_fitted_rule
