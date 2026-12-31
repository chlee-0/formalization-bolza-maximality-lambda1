/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22PhysicalComparison
import Bolza.PaperSkeleton.IntegratedChart.LengthBlockEnclosure
import Mathlib.Data.Rat.Floor

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22BlockInputs

open Analytic (Block BlockEnclosure)
open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.IntegratedChart.LengthBlockEnclosure (LengthBound TrialBound blockEnclosure_of_rule23)
open PaperSkeleton.Theta (ThetaFamily)
open PaperSkeleton.RationalBoxes (Box)
open PaperSkeleton.KYGlobal.ShortestMatching (FiniteComparison)
open ThetaFamily.Symmetry.ClosedDoubleFamily (closedDoubleFamily)
open Order22PhysicalComparison (problem tests)

def centerIndex (B : Block) (j : Fin 3) : Nat :=
  Int.toNat ⌊(B.center j - 2795 / 1000) / (130 / 1000)⌋

private theorem grid_at :
    ∀ (i : Fin Order22Data.data.blocks.size) (j : Fin 3),
      let B := Order22Data.data.blocks[i.val]
      centerIndex B j ≤ 5 ∧
        B.center j = (2795 + 130 * (centerIndex B j : ℚ)) / 1000 := by
  decide +kernel

/-- Recover the Taylor block index from each stored center. -/
theorem center_grid {i : Nat} {B : Block} (hB : Order22Data.data.blocks[i]? = some B) :
    ∀ j, centerIndex B j ≤ 5 ∧
      B.center j = (2795 + 130 * (centerIndex B j : ℚ)) / 1000 := by
  by_cases hi : i < Order22Data.data.blocks.size
  · have he : Order22Data.data.blocks[i] = B :=
      Option.some.inj (by simpa only [Array.getElem?_eq_getElem hi] using hB)
    subst B
    exact grid_at ⟨i, hi⟩
  · simp [getElem?_def, hi] at hB

theorem center_bounds {i : Nat} {B : Block} (hB : Order22Data.data.blocks[i]? = some B) :
    ∀ j, (2795 / 1000 : ℚ) ≤ B.center j ∧ B.center j ≤ 3445 / 1000 := by
  intro j
  obtain ⟨hk, he⟩ := center_grid hB j
  have hlo : 0 ≤ (centerIndex B j : ℚ) := by positivity
  have hhi : (centerIndex B j : ℚ) ≤ 5 := by exact_mod_cast hk
  rw [he]
  constructor <;> linarith only [hlo, hhi]

/-- Supply the block enclosures from the order-23 length and trial bounds. -/
theorem blockEnclosures (Q : Rule 23)
    (lengths : ∀ (i : Nat) (B : Block), Order22Data.data.blocks[i]? = some B → LengthBound B Q)
    (trials : ∀ (i : Nat) (B : Block), Order22Data.data.blocks[i]? = some B → TrialBound problem B) :
    ∀ (i : Nat) (B : Block), Order22Data.data.blocks[i]? = some B → BlockEnclosure problem B := by
  intro i B hB
  exact blockEnclosure_of_rule23 problem B Q (center_bounds hB) (fun _ _ => rfl)
    (lengths i B hB) (trials i B hB)

/-- The native comparison from a complete replay and the two analytic block bounds. -/
theorem finiteComparison_of_rule23 {T : ThetaFamily} (hT : T.surface = closedDoubleFamily)
    (Q : Rule 23)
    (lengths : ∀ (i : Nat) (B : Block), Order22Data.data.blocks[i]? = some B → LengthBound B Q)
    (trials : ∀ (i : Nat) (B : Block), Order22Data.data.blocks[i]? = some B → TrialBound problem B)
    {visits : List Replay.Visit} {leaves : List Box}
    (replay : Replay.Checked problem Order22Data.data RootCover.roots visits leaves) :
    FiniteComparison T tests :=
  Order22PhysicalComparison.finiteComparison hT (blockEnclosures Q lengths trials) replay

end Bolza.KYFiniteReplay.Order22BlockInputs

#print axioms Bolza.KYFiniteReplay.Order22BlockInputs.center_grid
#print axioms Bolza.KYFiniteReplay.Order22BlockInputs.center_bounds
#print axioms Bolza.KYFiniteReplay.Order22BlockInputs.blockEnclosures
#print axioms Bolza.KYFiniteReplay.Order22BlockInputs.finiteComparison_of_rule23
