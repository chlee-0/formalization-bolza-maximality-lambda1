/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TwistCylinder
import Mathlib.MeasureTheory.Group.Measure

/-! Area preservation of the arclength shear on the collar cylinder.
The radial measure can carry the hyperbolic area density and the restriction
to the collar band. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TwistCylinderArea

open MeasureTheory Set

/-- At each radius the shear preserves the Haar measure of the arclength
circle. The radial coordinate and its measure are preserved. -/
theorem shear_measurePreserving (ell w b : ℝ) (μ : Measure ℝ) (ν : Measure (AddCircle ell))
    [SFinite μ] [SFinite ν] [ν.IsAddHaarMeasure] :
    MeasurePreserving (TwistCylinder.shear ell w b) (μ.prod ν) (μ.prod ν) := by
  let T := TwistCylinder.shear ell w b
  have hT : Measurable T := T.continuous.measurable
  refine ⟨hT, Measure.ext fun S hS => ?_⟩
  rw [Measure.map_apply hT hS, Measure.prod_apply (hS.preimage hT), Measure.prod_apply hS]
  refine lintegral_congr fun r => ?_
  let c : AddCircle ell := TwistCylinder.shift w b r
  let A : Set (AddCircle ell) := Prod.mk r ⁻¹' S
  have hA : MeasurableSet A :=
    hS.preimage (measurable_const.prodMk measurable_id)
  have hRight := measurePreserving_add_right ν c
  change ν ((fun t : AddCircle ell => t + c) ⁻¹' A) = ν A
  rw [← Measure.map_apply hRight.measurable hA, hRight.map_eq]

end Bolza.PaperSkeleton.IntegratedChart.TwistCylinderArea

#print axioms Bolza.PaperSkeleton.IntegratedChart.TwistCylinderArea.shear_measurePreserving
