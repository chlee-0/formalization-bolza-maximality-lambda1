/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZGaussGeometry
import Bolza.KYBall.KYNativeZComplexEulerTail
import Bolza.KYBall.KYNativeZSeriesCoefficients

/-! Uniform denominator margins on the closed KY integration square. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDiskUniform

open Complex Set Polynomial
open KYNativeZChart (branch disk length)
open KYInverseSchwarzRows (lowerEuler upperEuler)
open KYNativeZComplexEulerTail (remainder_le)
open KYNativeZSeriesCoefficients (lower upper lower_eq upper_eq)

private theorem coefficient_zero (a b c : ℝ) :
    ordinaryHypergeometricCoefficient a b c 0 = 1 := by
  simp [ordinaryHypergeometricCoefficient]

theorem lower_deviation {w : ℂ} (hw : ‖w‖ ≤ (9 / 125 : ℝ)) :
    ‖lowerEuler w - 1‖ ≤ (1 / 10 : ℝ) := by
  have h := remainder_le (a := (1 / 8 : ℝ)) (b := (1 / 4 : ℝ)) (c := (7 / 8 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 hw (by norm_num)
  have hc := (lower_eq (1 : Fin 8)).symm
  norm_num [lower] at hc
  simp only [Finset.sum_range_one, pow_zero, mul_one] at h
  rw [coefficient_zero, Complex.ofReal_one, hc] at h
  simpa only [lowerEuler] using h.trans (by norm_num : (1 / 28 : ℝ) * (9 / 125) ^ 1 / (1 - 9 / 125) ≤ 1 / 10)

theorem lower_norm {w : ℂ} (hw : ‖w‖ ≤ (9 / 125 : ℝ)) :
    (9 / 10 : ℝ) ≤ ‖lowerEuler w‖ := by
  have hsmall := lower_deviation hw
  have hone : (1 : ℂ) - lowerEuler w + lowerEuler w = 1 := by ring
  have h := norm_add_le ((1 : ℂ) - lowerEuler w) (lowerEuler w)
  rw [hone, norm_one, norm_sub_rev] at h
  linarith only [h, hsmall]

theorem upper_deviation {w : ℂ} (hw : ‖w‖ ≤ (9 / 125 : ℝ)) :
    ‖upperEuler w - 1‖ ≤ (1 / 10 : ℝ) := by
  have h := remainder_le (a := (1 / 4 : ℝ)) (b := (3 / 8 : ℝ)) (c := (9 / 8 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 hw (by norm_num)
  have hc := (upper_eq (1 : Fin 8)).symm
  norm_num [upper] at hc
  simp only [Finset.sum_range_one, pow_zero, mul_one] at h
  rw [coefficient_zero, Complex.ofReal_one, hc] at h
  simpa only [upperEuler] using h.trans (by norm_num : (1 / 12 : ℝ) * (9 / 125) ^ 1 / (1 - 9 / 125) ≤ 1 / 10)

theorem upper_norm {w : ℂ} (hw : ‖w‖ ≤ (9 / 125 : ℝ)) :
    ‖upperEuler w‖ ≤ (11 / 10 : ℝ) := by
  have hsmall := upper_deviation hw
  have h := norm_add_le (upperEuler w - 1) (1 : ℂ)
  rw [sub_add_cancel, norm_one] at h
  linarith only [h, hsmall]

/-- The forward formula stays strictly inside the disk on the closed
square for the entire scale interval. -/
theorem disk_norm_le {c q t : ℝ} (hc : 3 ≤ c)
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖disk c q t‖ ≤ (11 / 12 : ℝ) := by
  let a : ℂ := (1 + I * (t : ℂ)) ^ (2⁻¹ : ℂ)
  have ha₂ : a ^ 2 = 1 + I * (t : ℂ) :=
    Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)
  have htNorm : ‖(t : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1] using ht.2
  have haNorm : ‖a‖ ≤ (3 / 2 : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [← norm_pow, ha₂]
    have h := norm_add_le (1 : ℂ) (I * (t : ℂ))
    rw [norm_one, norm_mul, norm_I, one_mul] at h
    linarith only [h, htNorm]
  have hLen : 1 ≤ length q t := Real.le_sqrt_of_sq_le (by
    have h : 0 ≤ q ^ 4 * (1 + t ^ 2) := by positivity
    linarith only [h])
  have hDen : 2 ≤ Real.sqrt (c * (1 + length q t)) := Real.le_sqrt_of_sq_le (by
    have h := mul_le_mul hc (show 2 ≤ 1 + length q t by linarith only [hLen])
      (by norm_num) (by linarith only [hc])
    linarith only [h])
  have hw := KYNativeZGaussGeometry.argument_norm_le hq ht
  have hH := lower_norm hw
  have hU := upper_norm hw
  have hqNorm : ‖(q : ℂ)‖ ≤ 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hq.1] using hq.2
  have hNum : ‖(q : ℂ)‖ * ‖a‖ ≤ (3 / 2 : ℝ) := by
    simpa only [one_mul] using mul_le_mul hqNorm haNorm (norm_nonneg a) zero_le_one
  have hFirst : ‖(q : ℂ)‖ * ‖a‖ / Real.sqrt (c * (1 + length q t)) ≤ (3 / 4 : ℝ) := by
    apply (div_le_iff₀ (show 0 < Real.sqrt (c * (1 + length q t)) by linarith only [hDen])).mpr
    linarith only [hNum, hDen]
  have hSecond : ‖upperEuler (branch q t ^ 4)‖ / ‖lowerEuler (branch q t ^ 4)‖ ≤ (11 / 9 : ℝ) := by
    apply (div_le_iff₀ (show 0 < ‖lowerEuler (branch q t ^ 4)‖ by linarith only [hH])).mpr
    linarith only [hU, hH]
  change ‖(q : ℂ) * a / (Real.sqrt (c * (1 + length q t)) : ℂ) *
    (upperEuler (branch q t ^ 4) / lowerEuler (branch q t ^ 4))‖ ≤ _
  have hDenNorm : ‖(Real.sqrt (c * (1 + length q t)) : ℂ)‖ =
      Real.sqrt (c * (1 + length q t)) := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [norm_mul, norm_div, norm_mul, norm_div, hDenNorm]
  exact (mul_le_mul hFirst hSecond (by positivity) (by norm_num)).trans (by norm_num)

end Bolza.KYBall.KYNativeZDiskUniform

#print axioms Bolza.KYBall.KYNativeZDiskUniform.lower_norm
#print axioms Bolza.KYBall.KYNativeZDiskUniform.upper_norm
#print axioms Bolza.KYBall.KYNativeZDiskUniform.disk_norm_le
#print axioms Bolza.KYBall.KYNativeZDiskUniform.lower_deviation
#print axioms Bolza.KYBall.KYNativeZDiskUniform.upper_deviation
