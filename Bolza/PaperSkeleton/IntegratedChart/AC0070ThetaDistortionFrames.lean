/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionShear
import Bolza.PaperSkeleton.IntegratedChart.LengthOriented
import Mathlib.Tactic.Ring

/-! The same-lift pointwise estimate in the two reflected Fermi frames.
The frames may differ from the upper-half-plane coordinate by positive
conformal factors at each source and target point. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFrames

open Complex
open WPNativeBeltramiDifferential (realDet real_matrix linearPart antiPart)
open WPNativeQuadraticPullback (upperExpression)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open TwistEnergy (matrixDistortion)
open AC0070ThetaDistortionShear (composition_hasFDerivAt)
open scoped UpperHalfPlane ComplexConjugate

local notation "DMap" => ℂ →L[ℝ] ℂ

/-- The constant-shear differential in the oriented tangential and
inward-radial frame of the collar. -/
def shearMap (b : ℝ) : DMap :=
  ContinuousLinearMap.id ℝ ℂ + b • (Complex.ofRealCLM.comp Complex.imCLM)

def mirror : DMap := -(Complex.conjCLE : DMap)

private theorem mirror_apply (z : ℂ) : mirror z = -conj z := rfl

private theorem shearMap_one (b : ℝ) : shearMap b 1 = 1 := by
  simp [shearMap]

private theorem shearMap_I (b : ℝ) : shearMap b I = (b : ℂ) + I := by
  simp [shearMap, Complex.real_smul, add_comm]

private theorem det_eq_matrix (D : DMap) :
    realDet D = (D 1).re * (D I).im - (D I).re * (D 1).im := by
  rw [realDet, ← LinearMap.det_toMatrix basisOneI, real_matrix, Matrix.det_fin_two] <;> rfl

private theorem shear_matrix (D : DMap) (b : ℝ) :
    let E := D.comp (shearMap b)
    matrixDistortion (E 1).re (E I).re (E 1).im (E I).im =
      matrixDistortion (D 1).re (b * (D 1).re + (D I).re)
        (D 1).im (b * (D 1).im + (D I).im) := by
  dsimp only
  have hI : D ((b : ℂ) + I) = b • D 1 + D I := by
    rw [show (b : ℂ) = b • (1 : ℂ) by simp [Complex.real_smul], map_add, map_smul]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    shearMap_one, shearMap_I, hI]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]

private theorem mirror_matrix (D : DMap) :
    let E := mirror.comp (D.comp mirror)
    matrixDistortion (E 1).re (E I).re (E 1).im (E I).im =
      matrixDistortion (D 1).re (D I).re (D 1).im (D I).im := by
  dsimp only
  have h1 : mirror 1 = -1 := by rw [mirror_apply]; simp
  have hI : mirror I = I := by rw [mirror_apply, Complex.conj_I, neg_neg]
  simp only [ContinuousLinearMap.comp_apply, h1, hI, map_neg, mirror_apply, map_neg,
    neg_neg, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  unfold matrixDistortion
  congr 1 <;> ring

private theorem mirror_shear (D : DMap) (b : ℝ) :
    (mirror.comp (D.comp mirror)).comp (shearMap b) =
      mirror.comp ((D.comp (shearMap (-b))).comp mirror) := by
  apply ContinuousLinearMap.ext
  intro z
  have hS (c : ℝ) (w : ℂ) : shearMap c w = w + (c * w.im : ℝ) := by
    simp [shearMap, Complex.real_smul]
  have hComm : mirror (shearMap b z) = shearMap (-b) (mirror z) := by
    apply Complex.ext <;> simp [hS, mirror_apply] <;> ring
  change mirror (D (mirror (shearMap b z))) = mirror (D (shearMap (-b) (mirror z)))
  rw [hComm]

/-- Read an actual lift's distortion using any positive conformal
coordinates at its source and target. -/
theorem density_in_frames (U : ℍ ≃ₜ ℍ) (z : ℍ) (D : DMap) {α β : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hD : 0 < realDet D)
    (h : ∀ v, fderiv ℝ (upperExpression U) (z : ℂ) v = β * D (α * v)) :
    CalibrationSum.distortion (coeff U) z =
      matrixDistortion (D 1).re (D I).re (D 1).im (D I).im := by
  let E := fderiv ℝ (upperExpression U) (z : ℂ)
  obtain ⟨hDet, hNorm⟩ := LengthMap.conformal_change (D := D) (D' := E) hα hβ h
  have hPos : 0 < realDet E := by
    rw [hDet]
    exact mul_pos (mul_pos (Complex.normSq_pos.mpr hβ) (Complex.normSq_pos.mpr hα)) hD
  have hLin : linearPart D ≠ 0 := by
    intro hzero
    rw [WPNativeBeltramiDifferential.determinant, hzero, Complex.normSq_zero, zero_sub] at hD
    exact (not_lt_of_ge (neg_nonpos.mpr (Complex.normSq_nonneg _))) hD
  have hCoeff : coeff U (z : ℂ) = antiPart E / linearPart E := ite_eq_left z.im_pos
  calc
    _ = Calibration.distortion (‖antiPart E / linearPart E‖ ^ 2) := by
      rw [CalibrationSum.distortion, Calibration.distortion, hCoeff]
    _ = Calibration.distortion (‖antiPart D / linearPart D‖ ^ 2) := by rw [hNorm]
    _ = _ := (TwistDensity.matrixDistortion_eq_of_coeff D
      (div_mul_cancel₀ (antiPart D) hLin).symm hD).symm

theorem shear_det (D : DMap) (b : ℝ) : realDet (D.comp (shearMap b)) = realDet D := by
  have hI : D ((b : ℂ) + I) = b • D 1 + D I := by
    rw [show (b : ℂ) = b • (1 : ℂ) by simp [Complex.real_smul], map_add, map_smul]
  rw [det_eq_matrix, det_eq_matrix, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, shearMap_one, shearMap_I, hI]
  simp only [Complex.add_re, Complex.add_im, Complex.real_smul, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, mul_zero, add_zero, sub_zero]
  ring

private theorem mirror_det (D : DMap) : realDet (mirror.comp (D.comp mirror)) = realDet D := by
  have h1 : mirror 1 = -1 := by rw [mirror_apply]; simp
  have hI : mirror I = I := by rw [mirror_apply, Complex.conj_I, neg_neg]
  rw [det_eq_matrix, det_eq_matrix]
  simp only [ContinuousLinearMap.comp_apply, h1, hI, map_neg, mirror_apply, map_neg,
    neg_neg, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im]
  ring

private theorem matrix_eq_distortion (D : DMap) (hD : 0 < realDet D) :
    matrixDistortion (D 1).re (D I).re (D 1).im (D I).im = LengthMap.distortion D := by
  have hLin : linearPart D ≠ 0 := by
    intro hzero
    rw [WPNativeBeltramiDifferential.determinant, hzero, Complex.normSq_zero, zero_sub] at hD
    exact (not_lt_of_ge (neg_nonpos.mpr (Complex.normSq_nonneg _))) hD
  exact TwistDensity.matrixDistortion_eq_of_coeff D
    (div_mul_cancel₀ (antiPart D) hLin).symm hD

/-- The signed shear pair estimate for a single positive length
differential in oriented orthonormal coordinates. -/
theorem shear_pair_distortion (A : DMap) (b : ℝ) (hA : 0 < realDet A) :
    let d := LengthMap.distortion A
    LengthMap.distortion (A.comp (shearMap b)) +
      LengthMap.distortion (A.comp (shearMap (-b))) ≤
        2 * (d + b ^ 2 / 4 * (11 / 10 * (1 + d) + 11 * d)) := by
  have hb : 0 < realDet (A.comp (shearMap b)) := by rwa [shear_det]
  have hnb : 0 < realDet (A.comp (shearMap (-b))) := by rwa [shear_det]
  have hM : 0 < (A 1).re * (A I).im - (A I).re * (A 1).im := by rwa [← det_eq_matrix]
  dsimp only
  rw [← matrix_eq_distortion A hA, ← matrix_eq_distortion _ hb, ← matrix_eq_distortion _ hnb,
    shear_matrix A b, shear_matrix A (-b)]
  exact TwistEnergy.pair_le hM b

/-- The two values are evaluated on the very same composite lift.
Angular reflection reverses the shear before the collar estimate. -/
private theorem composition_density_pair (L T : ℍ ≃ₜ ℍ) (z z' : ℍ) (D : DMap) (b : ℝ)
    {α₁ β₁ α₂ β₂ α₃ β₃ : ℂ}
    (hα₁ : α₁ ≠ 0) (hβ₁ : β₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ₂ : β₂ ≠ 0)
    (hα₃ : α₃ ≠ 0) (hβ₃ : β₃ ≠ 0) (hD : 0 < realDet D)
    (hL : ∀ v, fderiv ℝ (upperExpression L) (T z : ℂ) v = β₁ * D (α₁ * v))
    (hFirst : ∀ v, fderiv ℝ (upperExpression (T.trans L)) (z : ℂ) v =
      β₂ * (D.comp (shearMap b)) (α₂ * v))
    (hSecond : ∀ v, fderiv ℝ (upperExpression (T.trans L)) (z' : ℂ) v =
      β₃ * ((mirror.comp (D.comp mirror)).comp (shearMap b)) (α₃ * v)) :
    let d := CalibrationSum.distortion (coeff L) (T z)
    CalibrationSum.distortion (coeff (T.trans L)) z +
      CalibrationSum.distortion (coeff (T.trans L)) z' ≤
        2 * (d + b ^ 2 / 4 * (11 / 10 * (1 + d) + 11 * d)) := by
  have hPos : 0 < realDet (D.comp (shearMap b)) := by rwa [shear_det]
  have hPos' : 0 < realDet ((mirror.comp (D.comp mirror)).comp (shearMap b)) := by
    rwa [shear_det, mirror_det]
  have hMat : 0 < (D 1).re * (D I).im - (D I).re * (D 1).im := by rwa [← det_eq_matrix]
  dsimp only
  rw [density_in_frames L (T z) D hα₁ hβ₁ hD hL,
    density_in_frames (T.trans L) z _ hα₂ hβ₂ hPos hFirst,
    density_in_frames (T.trans L) z' _ hα₃ hβ₃ hPos' hSecond]
  rw [shear_matrix D b, mirror_shear D b, mirror_matrix (D.comp (shearMap (-b))),
    shear_matrix D (-b)]
  exact TwistEnergy.pair_le hMat b

/-- The chain rule uses exactly the length differential at the image
of the twist point. The intermediate conformal factors cancel. -/
private theorem composition_in_frames (L T : ℍ ≃ₜ ℍ) (z : ℍ) (D : DMap)
    (b : ℝ) {α β γ : ℂ} (hα : α ≠ 0)
    (hdL : DifferentiableAt ℝ (upperExpression L) (T z : ℂ))
    (hdT : DifferentiableAt ℝ (upperExpression T) (z : ℂ))
    (hL : ∀ v, fderiv ℝ (upperExpression L) (T z : ℂ) v = β * D (α * v))
    (hT : ∀ v, fderiv ℝ (upperExpression T) (z : ℂ) v =
      α⁻¹ * shearMap b (γ * v)) :
    ∀ v, fderiv ℝ (upperExpression (T.trans L)) (z : ℂ) v =
      β * (D.comp (shearMap b)) (γ * v) := by
  intro v
  rw [(composition_hasFDerivAt L T z hdL hdT).fderiv, ContinuousLinearMap.comp_apply, hL, hT]
  rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul, ContinuousLinearMap.comp_apply]

/-- Pointwise collar estimate for the actual length lift and twist lift.
The hypotheses give the two Fermi derivatives of the twist and the
seam-reflection expression for the length lift. -/
theorem collar_pair_of_lift_derivatives (L T : ℍ ≃ₜ ℍ) (z z' : ℍ) (D : DMap) (b : ℝ)
    {α β γ α' β' γ' : ℂ}
    (hα : α ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0)
    (hα' : α' ≠ 0) (hβ' : β' ≠ 0) (hγ' : γ' ≠ 0)
    (hD : 0 < realDet D)
    (hdL : DifferentiableAt ℝ (upperExpression L) (T z : ℂ))
    (hdL' : DifferentiableAt ℝ (upperExpression L) (T z' : ℂ))
    (hdT : DifferentiableAt ℝ (upperExpression T) (z : ℂ))
    (hdT' : DifferentiableAt ℝ (upperExpression T) (z' : ℂ))
    (hL : ∀ v, fderiv ℝ (upperExpression L) (T z : ℂ) v = β * D (α * v))
    (hL' : ∀ v, fderiv ℝ (upperExpression L) (T z' : ℂ) v =
      β' * (mirror.comp (D.comp mirror)) (α' * v))
    (hT : ∀ v, fderiv ℝ (upperExpression T) (z : ℂ) v = α⁻¹ * shearMap b (γ * v))
    (hT' : ∀ v, fderiv ℝ (upperExpression T) (z' : ℂ) v = α'⁻¹ * shearMap b (γ' * v)) :
    let d := CalibrationSum.distortion (coeff L) (T z)
    CalibrationSum.distortion (coeff (T.trans L)) z +
      CalibrationSum.distortion (coeff (T.trans L)) z' ≤
        2 * (d + b ^ 2 / 4 * (11 / 10 * (1 + d) + 11 * d)) :=
  composition_density_pair L T z z' D b hα hβ hγ hβ hγ' hβ' hD hL
    (composition_in_frames L T z D b hα hdL hdT hL hT)
    (composition_in_frames L T z' (mirror.comp (D.comp mirror)) b hα' hdL' hdT' hL' hT')

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFrames
