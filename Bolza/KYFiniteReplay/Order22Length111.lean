/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22LengthInputs
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block111

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22Length111

open Order22LengthInputs
open Order22BlockInputs (centerIndex)
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor
open Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate

def slot : Slot := ⟨3, by decide +kernel⟩

private theorem center_indices : ∀ j, centerIndex (blockAt slot) j = (![ 1, 1, 1 ] : Fin 3 → ℕ) j := by
  decide +kernel

/-- The evaluated Taylor estimate at replay slot 3. -/
theorem taylor : TaylorBound slot := by
  intro ξ l hξ hNear hl tR gR ht hg
  have hNear' (j : Fin 3) : Ne (![Block111.c 1, Block111.c 1, Block111.c 1] j) Block111.rd (ξ j) (l j) := by
    have hj := hNear j
    change Ne (((2795 + 130 * (centerIndex (blockAt slot) j : ℤ)) * 2 ^ 40 + 500) / 1000)
      (65 * 2 ^ 40 / 1000) (ξ j) (l j) at hj
    rw [center_indices j] at hj
    fin_cases j <;> exact hj
  exact Block111.block_q hξ hNear' hl ht hg

end Bolza.KYFiniteReplay.Order22Length111

#print axioms Bolza.KYFiniteReplay.Order22Length111.taylor
