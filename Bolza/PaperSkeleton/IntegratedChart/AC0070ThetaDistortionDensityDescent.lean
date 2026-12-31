/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDeckDistortion
import Bolza.ThinPartAmbientL2

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDensityDescent

open MeasureTheory Set
open PaperSkeleton.Model (Surface)
open ThetaChart.MarkingReplacement (Fibres)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open ThinPartAmbientCharts (localChart localChart_symm)
open ThinPartEmbeddedCollar (ambientProjection)
open ThinPartFermi (lift lift_continuous)
open WPNativeQuadraticPullback (upperExpression)
open AC0070ThetaDistortionDeckDistortion (distortion_eq_on_fibres)
open scoped UpperHalfPlane

/-- Glue the countable quotient chart sections on the actual Borel
partition to choose one measurable lift of every native point. -/
theorem exists_measurable_section (X : Surface) :
    ∃ s : X.carrier → ℍ, Measurable s ∧ ∀ x, X.projection (s x) = x := by
  let C := ThinPartAmbientL2.canonicalCover X.group X.disjoint
  let F (n : ℕ) (q : C.cell n) : ℍ := lift 1 (localChart X.group X.disjoint (C.point n).out q.val)
  have hF (n : ℕ) : Measurable (F n) := by
    have h := (localChart X.group X.disjoint (C.point n).out).continuousOn.comp_continuous
      continuous_subtypeVal (fun q : C.cell n => C.cell_subset n q.property)
    exact ((lift_continuous 1).comp h).measurable
  refine ⟨C.glue F ∘ X.quotient.symm,
    (C.glue_measurable F hF).comp X.quotient.symm.continuous.measurable, ?_⟩
  intro x
  let q := X.quotient.symm x
  obtain ⟨n, hn⟩ := C.mem_cell q
  change X.projection (C.glue F q) = x
  rw [C.glue_of_mem F hn, ← X.projection_eq]
  have hq : ambientProjection X.group (F n ⟨q, hn⟩) = q := by
    let e := localChart X.group X.disjoint (C.point n).out
    change ambientProjection X.group (lift 1 (e q)) = q
    exact (localChart_symm X.group X.disjoint (C.point n).out (e q)).symm.trans
      (e.left_inv (C.cell_subset n hn))
  rw [hq]
  exact X.quotient.apply_symm_apply x

/-- The distortion density of a native lift is Borel on the cover. -/
theorem distortion_measurable (U : ℍ ≃ₜ ℍ) :
    Measurable (CalibrationSum.distortion (coeff U)) := by
  have h : CalibrationSum.distortion (coeff U) =
      (fun z : ℍ => LengthMap.distortion (fderiv ℝ (upperExpression U) (z : ℂ))) := by
    funext z
    have hp : 0 < (z : ℂ).im := z.im_pos
    rw [CalibrationSum.distortion, coeff, if_pos hp, LengthMap.distortion]
  rw [h]
  exact LengthMap.HalfLengths.distortion_measurable (upperExpression U)

/-- The distortion density of the same native lift descends to a
measurable function and agrees at every lift of each native point. -/
theorem exists_native_distortion {X Y : Surface} (U : ℍ ≃ₜ ℍ) (hU : Fibres X Y U) :
    ∃ d : X.carrier → ℝ, Measurable d ∧ ∀ z : ℍ,
      CalibrationSum.distortion (coeff U) z = d (X.projection z) := by
  obtain ⟨s, hMeas, hs⟩ := exists_measurable_section X
  refine ⟨CalibrationSum.distortion (coeff U) ∘ s,
    (distortion_measurable U).comp hMeas, ?_⟩
  intro z
  exact distortion_eq_on_fibres U hU (hs (X.projection z)).symm

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDensityDescent
