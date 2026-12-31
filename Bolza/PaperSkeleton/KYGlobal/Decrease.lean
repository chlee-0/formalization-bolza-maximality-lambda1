/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.CoordinateTop
import Bolza.KYBall.NativeMarkedErrorFrame
import Bolza.KYBall.OctagonMarkedDeveloping
import Mathlib.Tactic.NormNum

/-! KY decrease from native coordinate data or marked inputs.
The marked construction uses the octagon center and midpoint marks. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.Decrease

open KYBall
open KYBall.MarkedFrameTypes (markedGeometry Intertwiner Realizes)
open KYBall.FrameRealizeColumns (Cover)
open WPNativeBolzaEvaluation (S_B)
open LocalMaxTopComponents (CoefficientDecrease)

private theorem kyDecrease_of_inputs_and_oddness (A : Cover) (hS : S_B)
    (inputs : Inputs.KYInputs markedGeometry A)
    (hOdd : FrameRealizeColumns.AntipodalOddOnFirst A) :
    Statement.KYDecrease markedGeometry A hS (3 / 10) := by
  have hR : (3 / 10 : ℝ) ≤ 3 / 10 := le_rfl
  exact JoinFamilyBudgets.ky_decrease_of_upstream markedGeometry A hS hR inputs
    IntegralTop.energyInputs (fun Q inp => JoinMassBudget.mass_budget_of_upstream hS hR Q inp hOdd
      (IntegralTop.alternatingInputs Q inp))

private theorem kyDecrease_of_first_data (A : Cover) (hS : S_B)
    (T : Intertwiner) (hT : T ≠ 0) (hspan : MarkedFrameTypes.SpansFirst A T)
    (hOdd : FrameRealizeColumns.AntipodalOddOnFirst A)
    (hBounds : ∀ (T : Intertwiner) (P : Inputs.Frame markedGeometry A) (a : ℝ),
      T ≠ 0 → a ≠ 0 → Realizes A T P a → Inputs.Bounds P ∨ Inputs.Bounds (FrameNeg.neg P)) :
    Statement.KYDecrease markedGeometry A hS (3 / 10) := by
  obtain ⟨P, a, ha, hP⟩ := FrameRealize.frame_realization_of_antipodal A hOdd T hT hspan
  exact kyDecrease_of_inputs_and_oddness A hS
    (FrameNeg.kyInputs_of_signed P (hBounds T P a hT ha hP)) hOdd

private theorem restrict_decrease (A : Cover) (hS : S_B)
    (hky : Statement.KYDecrease markedGeometry A hS (3 / 10)) :
    CoefficientDecrease markedGeometry A hS (2483 / 10000) := by
  have hR : (3 / 10 : ℝ) ≤ 3 / 10 := le_rfl
  have decrease : CoefficientDecrease markedGeometry A hS (3 / 10) :=
    Statement.coefficientDecrease_of_kyDecrease markedGeometry A hS hR hky
  have htheta : (2483 / 10000 : ℝ) ≤ 3 / 10 := by norm_num
  intro t xh yh ht hrad hu hs m
  exact decrease t xh yh ht (hrad.trans htheta) hu hs m

/-- The coordinate trial gives quantitative decrease on the full KY ball. -/
theorem kyDecrease_of_marked_coordinates (A : Cover) (hS : S_B)
    (hBounds : ∀ (T : Intertwiner) (P : Inputs.Frame markedGeometry A) (a : ℝ),
      T ≠ 0 → a ≠ 0 → Realizes A T P a → Inputs.Bounds P ∨ Inputs.Bounds (FrameNeg.neg P)) :
    Statement.KYDecrease markedGeometry A hS (3 / 10) := by
  obtain ⟨T, hT, hspan, hOdd⟩ := CoordinateTop.first_data A hS
  exact kyDecrease_of_first_data A hS T hT hspan hOdd hBounds

/-- The coordinate trial supplies the first-space data for the theta ball. -/
theorem coefficientDecrease_of_marked_coordinates (A : Cover) (hS : S_B)
    (hBounds : ∀ (T : Intertwiner) (P : Inputs.Frame markedGeometry A) (a : ℝ),
      T ≠ 0 → a ≠ 0 → Realizes A T P a → Inputs.Bounds P ∨ Inputs.Bounds (FrameNeg.neg P)) :
    CoefficientDecrease markedGeometry A hS (2483 / 10000) :=
  restrict_decrease A hS (kyDecrease_of_marked_coordinates A hS hBounds)

/-- One frame with KY bounds gives decrease on the full KY ball. -/
theorem kyDecrease_of_marked_inputs (A : Cover) (hS : S_B)
    (inputs : Inputs.KYInputs markedGeometry A) :
    Statement.KYDecrease markedGeometry A hS (3 / 10) := by
  obtain ⟨_, _, _, hOdd⟩ := CoordinateTop.first_data A hS
  exact kyDecrease_of_inputs_and_oddness A hS inputs hOdd

/-- The fixed axis comparison supplies first-space oddness for the
marked KY decrease. -/
theorem kyDecrease_of_inputs_and_axis_marks (A : Cover) (hS : S_B)
    (inputs : Inputs.KYInputs markedGeometry A) :
    Statement.KYDecrease markedGeometry A hS (3 / 10) := by
  obtain ⟨N⟩ := OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F, hc, hm⟩ := OctagonMarkedDeveloping.exists_axis_comparison N
  exact kyDecrease_of_inputs_and_oddness A hS inputs
    (NativeMarkedErrorFrame.antipodal_odd_on_first_of_comparison A F hc hm)

theorem coefficientDecrease_of_marked_inputs (A : Cover) (hS : S_B)
    (inputs : Inputs.KYInputs markedGeometry A) :
    CoefficientDecrease markedGeometry A hS (2483 / 10000) :=
  restrict_decrease A hS (kyDecrease_of_marked_inputs A hS inputs)

end Bolza.PaperSkeleton.KYGlobal.Decrease

set_option pp.fullNames true
#print axioms Bolza.PaperSkeleton.KYGlobal.Decrease.kyDecrease_of_marked_coordinates
#print axioms Bolza.PaperSkeleton.KYGlobal.Decrease.kyDecrease_of_marked_inputs
#print axioms Bolza.PaperSkeleton.KYGlobal.Decrease.coefficientDecrease_of_marked_coordinates
#print axioms Bolza.PaperSkeleton.KYGlobal.Decrease.coefficientDecrease_of_marked_inputs
#print axioms Bolza.PaperSkeleton.KYGlobal.Decrease.kyDecrease_of_inputs_and_axis_marks
