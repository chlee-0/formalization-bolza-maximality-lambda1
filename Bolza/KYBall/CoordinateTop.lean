/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.FrameNeg
import Bolza.KYBall.FrameRealize
import Bolza.KYBall.IntegralTop
import Bolza.KYBall.JoinTop
import Bolza.KYBall.MarkedFirstData
import Bolza.SpectralTrace.NativeSixthSlot

/-! KY local decrease from the native marked rotation triple. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.CoordinateTop

open WPNativeBolzaEvaluation LocalMaxTopComponents LocalMaxTop
open scoped InnerProductSpace
open MarkedFrameTypes FrameRealizeColumns JoinFamilyBudgets JoinMassBudget

set_option linter.unusedVariables false in
/-- The native sixth-slot count supplies the marked rotation triple and its antipodal oddness.
The systole argument is retained for the callers of this interface. -/
theorem first_data (A : Cover) (hS : S_B) :
    ∃ T : Intertwiner, T ≠ 0 ∧ SpansFirst A T ∧ AntipodalOddOnFirst A :=
  MarkedFirstData.first_data A (SpectralTrace.NativeSixthSlot.sixth_slot_gt markedGeometry A)

private theorem lqual_of_inputs_and_oddness (A : Cover) (hS : S_B)
    (inputs : Inputs.KYInputs markedGeometry A) (hOdd : AntipodalOddOnFirst A)
    (hFamily : ∃ R : ℝ, 0 < R ∧ FamilyRealization markedGeometry hS R) :
    LQual markedGeometry A hS :=
  JoinTop.lqual_of_upstream markedGeometry A hS inputs
    IntegralTop.energyInputs (fun Q inp => mass_budget_of_upstream hS le_rfl Q inp hOdd
      (IntegralTop.alternatingInputs Q inp)) hFamily

/-- One frame with KY bounds suffices. The marked trial supplies the
antipodal oddness of the first eigenspace. -/
theorem lqual_of_marked_inputs (A : Cover) (hS : S_B)
    (inputs : Inputs.KYInputs markedGeometry A)
    (hFamily : ∃ R : ℝ, 0 < R ∧ FamilyRealization markedGeometry hS R) :
    LQual markedGeometry A hS := by
  obtain ⟨_, _, _, hOdd⟩ := first_data A hS
  exact lqual_of_inputs_and_oddness A hS inputs hOdd hFamily

theorem lqual_of_marked_coordinates (A : Cover) (hS : S_B)
    (hBounds : ∀ (T : Intertwiner) (P : Inputs.Frame markedGeometry A) (a : ℝ),
      T ≠ 0 → a ≠ 0 → Realizes A T P a → Inputs.Bounds P ∨ Inputs.Bounds (FrameNeg.neg P))
    (hFamily : ∃ R : ℝ, 0 < R ∧ FamilyRealization markedGeometry hS R) :
    LQual markedGeometry A hS := by
  obtain ⟨T, hT, hspan, hOdd⟩ := first_data A hS
  obtain ⟨P, a, ha, hP⟩ := FrameRealize.frame_realization_of_antipodal A hOdd T hT hspan
  exact lqual_of_inputs_and_oddness A hS
    (FrameNeg.kyInputs_of_signed P (hBounds T P a hT ha hP)) hOdd hFamily

end Bolza.KYBall.CoordinateTop

set_option pp.fullNames true
#print axioms Bolza.KYBall.CoordinateTop.first_data
#print axioms Bolza.KYBall.CoordinateTop.lqual_of_marked_coordinates
#print axioms Bolza.KYBall.CoordinateTop.lqual_of_marked_inputs
