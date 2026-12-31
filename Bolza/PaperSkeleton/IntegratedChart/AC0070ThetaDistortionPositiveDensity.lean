/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFrames
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionNull

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPositiveDensity

open MeasureTheory Set
open PaperSkeleton.Model (Surface projection_surjective)
open WPNativeBeltramiDifferential (realDet linearPart antiPart determinant)
open WPNativeQuadraticPullback (upperExpression)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open AC0070ThetaDistortionFrames (shearMap shear_det)
open AC0070ThetaDistortionProjectionNull (ae_all_lifts)
open AC0070ThetaDistortionShear (composition_hasFDerivAt)
open scoped UpperHalfPlane

/-- A positive real determinant gives a nonnegative coefficient density
on the actual upper half-plane. -/
theorem distortion_nonneg_of_positive (U : ℍ ≃ₜ ℍ) (z : ℍ)
    (h : 0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ))) :
    0 ≤ CalibrationSum.distortion (coeff U) z := by
  let A := fderiv ℝ (upperExpression U) (z : ℂ)
  have hd : Complex.normSq (antiPart A) < Complex.normSq (linearPart A) :=
    sub_pos.mp (by simpa only [determinant] using h)
  have hp : 0 < (z : ℂ).im := z.im_pos
  have hμ : Complex.normSq (coeff U (z : ℂ)) < 1 := by
    rw [coeff, if_pos hp, Complex.normSq_div]
    exact (div_lt_one ((Complex.normSq_nonneg (antiPart A)).trans_lt hd)).mpr hd
  have hμ' : ‖coeff U (z : ℂ)‖ ^ 2 < 1 := by simpa only [Complex.normSq_eq_norm_sq] using hμ
  exact div_nonneg (sq_nonneg _) (sub_nonneg.mpr hμ'.le)

/-- One physical twist differential has determinant of positive sign,
and preserves the positive sign of the length leg in the composition. -/
theorem composition_positive_of_shear_frame (L T : ℍ ≃ₜ ℍ) (z : ℍ) (s : ℝ)
    {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hdL : DifferentiableAt ℝ (upperExpression L) (T z : ℂ))
    (hdT : DifferentiableAt ℝ (upperExpression T) (z : ℂ))
    (hDet : 0 < realDet (fderiv ℝ (upperExpression L) (T z : ℂ)))
    (hT : ∀ v, fderiv ℝ (upperExpression T) (z : ℂ) v = β * shearMap s (α⁻¹ * v)) :
    0 < realDet (fderiv ℝ (upperExpression (T.trans L)) (z : ℂ)) := by
  let A := fderiv ℝ (upperExpression L) (T z : ℂ)
  let D := A.comp (ContinuousLinearMap.mul ℝ ℂ β)
  let S := D.comp (shearMap s)
  have hD : 0 < realDet D := by
    have he := (LengthMap.conformal_change (D := A) (D' := D) hβ one_ne_zero
      (fun v => (one_mul (A (β * v))).symm)).1
    rw [he]
    exact mul_pos (mul_pos (Complex.normSq_pos.mpr one_ne_zero) (Complex.normSq_pos.mpr hβ)) hDet
  have hS : 0 < realDet S := by
    change 0 < realDet (D.comp (shearMap s))
    rwa [shear_det]
  have he (v : ℂ) : fderiv ℝ (upperExpression (T.trans L)) (z : ℂ) v = 1 * S (α⁻¹ * v) := by
    rw [(composition_hasFDerivAt L T z hdL hdT).fderiv, ContinuousLinearMap.comp_apply, hT, one_mul]
    rfl
  rw [(LengthMap.conformal_change (inv_ne_zero hα) one_ne_zero he).1]
  exact mul_pos (mul_pos (Complex.normSq_pos.mpr one_ne_zero)
    (Complex.normSq_pos.mpr (inv_ne_zero hα))) hS

/-- The density descended from any positive native lift is nonnegative
almost everywhere on its source surface. -/
theorem ae_distortion_nonneg {X : Surface} (U : ℍ ≃ₜ ℍ) {δ : X.carrier → ℝ}
    (h : ∀ᵐ z : ℍ ∂(volume : Measure ℍ), 0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ)))
    (hδ : ∀ z, CalibrationSum.distortion (coeff U) z = δ (X.projection z)) :
    ∀ᵐ x ∂PaperSkeleton.Model.volume X, 0 ≤ δ x := by
  filter_upwards [ae_all_lifts X h] with x hx
  obtain ⟨z, hz⟩ := projection_surjective X x
  simpa only [hδ, hz] using distortion_nonneg_of_positive U z (hx z hz)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPositiveDensity
