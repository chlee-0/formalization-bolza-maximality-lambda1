/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionFrames

/-! A coefficient bound below one for the composition with a shear. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.ShearCap
open Complex WPNativeBeltramiDifferential
open WPNativeQuadraticPullback (upperExpression)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open AC0070ThetaDistortionFrames (shearMap shear_det)
open AC0070ThetaDistortionShear (composition_hasFDerivAt)
open scoped UpperHalfPlane

local notation "V" => ℂ →L[ℝ] ℂ

/-- The bound for the composite: `k` for the length lift, `B` for the shear. -/
def cap (k B : ℝ) : ℝ := √(1 - (1 - k ^ 2) / (1 + B) ^ 2)

theorem cap_lt_one {k B : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) (hB : 0 ≤ B) : cap k B < 1 := by
  have a : 0 < (1 - k ^ 2) / (1 + B) ^ 2 := div_pos (by nlinarith) (by positivity)
  rw [cap, Real.sqrt_lt' one_pos]
  linarith

theorem le_cap {k B : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) (hB : 0 ≤ B) : k ≤ cap k B := by
  refine Real.le_sqrt_of_sq_le ?_
  have a : (1 - k ^ 2) / (1 + B) ^ 2 ≤ 1 - k ^ 2 := div_le_self (by nlinarith) (one_le_pow₀ (by linarith))
  linarith

/-- The coefficient after a shear, for a real linear map with positive determinant. -/
theorem ratio_shear {D : V} {k B s : ℝ} (hD : 0 < realDet D) (h0 : 0 ≤ k) (h1 : k < 1) (hs : |s| ≤ B) (hk : ‖antiPart D / linearPart D‖ ≤ k) :
    ‖antiPart (D.comp (shearMap s)) / linearPart (D.comp (shearMap s))‖ ≤ cap k B := by
  let S := D.comp (shearMap s)
  have hB : 0 ≤ B := (abs_nonneg s).trans hs
  have nz (E : V) (hE : 0 < realDet E) : 0 < ‖linearPart E‖ := by
    rw [norm_pos_iff]
    intro e
    rw [determinant, e, normSq_zero, zero_sub] at hE
    linarith [normSq_nonneg (antiPart E)]
  have hS : realDet S = realDet D := shear_det D s
  have l0 := nz D hD
  have q0 := nz S (hS ▸ hD)
  have m1 : ‖antiPart D‖ ≤ k * ‖linearPart D‖ := by rwa [norm_div, div_le_iff₀ l0] at hk
  have eL : linearPart S = linearPart D - I * s / 2 * (linearPart D + antiPart D) := by
    have a : S 1 = D 1 := by simp [S, shearMap]
    have b : S I = s * D 1 + D I := by
      change D (shearMap s I) = _
      rw [show shearMap s I = s • (1 : ℂ) + I by simp [shearMap, add_comm], map_add, map_smul, real_smul]
    rw [linearPart, linearPart, antiPart, a, b]
    ring
  have q1 : ‖linearPart S‖ ≤ ‖linearPart D‖ * (1 + B) := by
    have n : ‖I * (s : ℂ) / 2‖ = |s| / 2 := by simp
    calc ‖linearPart S‖ ≤ ‖linearPart D‖ + |s| / 2 * (‖linearPart D‖ + ‖antiPart D‖) := by
          rw [eL]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul, n]
          gcongr
          exact norm_add_le _ _
      _ ≤ ‖linearPart D‖ + B / 2 * (‖linearPart D‖ + ‖linearPart D‖) := by
          gcongr
          exact m1.trans (mul_le_of_le_one_left l0.le h1.le)
      _ = ‖linearPart D‖ * (1 + B) := by ring
  have d1 : (1 - k ^ 2) * ‖linearPart D‖ ^ 2 ≤ ‖linearPart S‖ ^ 2 - ‖antiPart S‖ ^ 2 := by
    have := hS
    rw [determinant, determinant, normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq, normSq_eq_norm_sq] at this
    have m2 := pow_le_pow_left₀ (norm_nonneg _) m1 2
    rw [mul_pow] at m2
    linarith
  refine Real.le_sqrt_of_sq_le ?_
  change ‖antiPart S / linearPart S‖ ^ 2 ≤ _
  have p : 0 < (1 + B) ^ 2 := by positivity
  have q2 : ‖linearPart S‖ ^ 2 ≤ ‖linearPart D‖ ^ 2 * (1 + B) ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) q1 2
  have q3 : (1 - k ^ 2) / (1 + B) ^ 2 * ‖linearPart S‖ ^ 2 ≤ (1 - k ^ 2) * ‖linearPart D‖ ^ 2 := by
    have r : 0 ≤ (1 - k ^ 2) / (1 + B) ^ 2 := div_nonneg (by nlinarith) p.le
    refine (mul_le_mul_of_nonneg_left q2 r).trans_eq ?_
    field_simp
  rw [norm_div, div_pow, div_le_iff₀ (pow_pos q0 2)]
  linarith

/-- **One bound for the composite in a shear frame.** -/
theorem composition_cap_of_shear_frame (L T : ℍ ≃ₜ ℍ) (z : ℍ) (s : ℝ) {α β : ℂ} (hα : α ≠ 0) (hβ : β ≠ 0)
    (hdL : DifferentiableAt ℝ (upperExpression L) (T z : ℂ)) (hdT : DifferentiableAt ℝ (upperExpression T) (z : ℂ))
    (hDet : 0 < realDet (fderiv ℝ (upperExpression L) (T z : ℂ)))
    (hT : ∀ v, fderiv ℝ (upperExpression T) (z : ℂ) v = β * shearMap s (α⁻¹ * v))
    {k B : ℝ} (h0 : 0 ≤ k) (h1 : k < 1) (hs : |s| ≤ B) (hk : ‖coeff L (T z : ℂ)‖ ≤ k) :
    ‖coeff (T.trans L) (z : ℂ)‖ ≤ cap k B := by
  have c (U : ℍ ≃ₜ ℍ) (w : ℍ) : coeff U (w : ℂ) = antiPart (fderiv ℝ (upperExpression U) w) / linearPart (fderiv ℝ (upperExpression U) w) :=
    ite_eq_left w.im_pos
  let A := fderiv ℝ (upperExpression L) (T z : ℂ)
  let D := A.comp (ContinuousLinearMap.mul ℝ ℂ β)
  obtain ⟨d1, d2⟩ := LengthMap.conformal_change (D := A) (D' := D) hβ one_ne_zero (fun v => (one_mul (A (β * v))).symm)
  have hD : 0 < realDet D := by
    rw [d1]
    exact mul_pos (mul_pos (normSq_pos.mpr one_ne_zero) (normSq_pos.mpr hβ)) hDet
  have he (v : ℂ) : fderiv ℝ (upperExpression (T.trans L)) (z : ℂ) v = 1 * (D.comp (shearMap s)) (α⁻¹ * v) := by
    rw [(composition_hasFDerivAt L T z hdL hdT).fderiv, ContinuousLinearMap.comp_apply, hT, one_mul]
    rfl
  rw [c] at hk ⊢
  rw [(LengthMap.conformal_change (inv_ne_zero hα) one_ne_zero he).2]
  exact ratio_shear hD h0 h1 hs (d2.trans_le hk)

end Bolza.PaperSkeleton.IntegratedChart.ShearCap

#print axioms Bolza.PaperSkeleton.IntegratedChart.ShearCap.cap_lt_one
#print axioms Bolza.PaperSkeleton.IntegratedChart.ShearCap.le_cap
#print axioms Bolza.PaperSkeleton.IntegratedChart.ShearCap.composition_cap_of_shear_frame
