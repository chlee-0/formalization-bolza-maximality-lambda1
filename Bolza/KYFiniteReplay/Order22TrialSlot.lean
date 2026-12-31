/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22LengthInputs
import Bolza.KYFiniteReplay.Order22TrialInputs
import Bolza.KYFiniteReplay.Order22TrialCoefficientWitness

/-! Apply the order-23 trial estimate at the actual replay slot. The integer
rule evaluation remains the per-slot premise. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialSlot

open Analytic (Block)
open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.Theta (Lengths)
open PaperSkeleton.IntegratedChart.LengthBlockEnclosure (TrialBound)
open PaperSkeleton.IntegratedChart.TrialTaylor.Compare (RuleBound)
open PaperSkeleton.IntegratedChart.TrialTaylor.Rule (nodes)
open Order22TrialCoefficientData (Slot data)
open Order22TrialCoefficientCheck (areaBound area_bound diagonalCorrection meanAllowance meanRow)
open Order22TrialInputs (correction lengthModel trialBound_of_rule)
open Order22PhysicalComparison (problem)

private theorem slotLookup (i : Slot) :
    Order22Data.data.blocks[i.val]? = some Order22Data.data.blocks[i.val] :=
  Array.getElem?_eq_getElem i.isLt

/-- The remaining evaluated trial rule on the concrete length block. -/
def EvaluatedRule (i : Slot) (Q : Rule 23) : Prop :=
  let B := Order22Data.data.blocks[i.val]
  let grid := Order22BlockInputs.center_bounds (slotLookup i)
  ∀ (l : Lengths) (hl : B.contains l),
    RuleBound (data i) (B.xi l) (nodes Q.nodes Q.weights (lengthModel B grid l hl))

/-- Give the physical trial bound from the evaluated rule, signed coefficient
witness, and area cap at one replay slot. -/
theorem trial_bound (i : Slot) (Q : Rule 23) (rules : EvaluatedRule i Q) :
    TrialBound problem Order22Data.data.blocks[i.val] := by
  obtain ⟨hArea, hNonneg, hPi⟩ := area_bound i
  have hBudget : ((data i).u : ℝ) / 2 ^ 100 ≤ (areaBound (data i) : ℝ) := by
    unfold areaBound
    push_cast <;> exact le_rfl
  have hCorrection : (diagonalCorrection (data i) : ℝ) = correction (data i) := by
    unfold diagonalCorrection correction
    push_cast [Rat.cast_max] <;> rfl
  refine trialBound_of_rule _ (Order22BlockInputs.center_bounds (slotLookup i)) Q
    (data i) (areaBound (data i) : ℝ) hArea hNonneg hPi hBudget rules ?_
  intro l _ m hm
  have hm' : ∀ j, |m j -
      PaperSkeleton.IntegratedChart.TrialTaylor.Model.qv
        (Order22Data.data.blocks[i.val].xi l) (meanRow (data i) j) / 2 ^ 40| ≤
      (meanAllowance (data i) : ℝ) := by
    intro j
    unfold meanAllowance meanRow
    push_cast
    exact hm j
  simpa only [hCorrection] using
    Order22TrialCoefficientWitness.coefficient_witness i (Order22Data.data.blocks[i.val].xi l) m hm'

/-- Apply the slot bounds to the optional array entries used by replay. -/
theorem trial_bounds (Q : Rule 23) (rules : ∀ i : Slot, EvaluatedRule i Q)
    {i : Nat} {B : Block} (hB : Order22Data.data.blocks[i]? = some B) :
    TrialBound problem B := by
  by_cases hi : i < Order22Data.data.blocks.size
  · have he : Order22Data.data.blocks[i] = B :=
      Option.some.inj (by simpa only [Array.getElem?_eq_getElem hi] using hB)
    subst B
    exact trial_bound ⟨i, hi⟩ Q (rules ⟨i, hi⟩)
  · simp [hi] at hB

end Bolza.KYFiniteReplay.Order22TrialSlot

#print axioms Bolza.KYFiniteReplay.Order22TrialSlot.trial_bound
#print axioms Bolza.KYFiniteReplay.Order22TrialSlot.trial_bounds
