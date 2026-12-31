/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZChart

/-! The shorter density uses the norm of the forward branch to cancel
two powers of the square parameter. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZShortDensity

open Complex
open Set
open KYNativeZChart (length branch branch_eq)

private theorem length_pos (q t : ℝ) : 0 < length q t :=
  Real.sqrt_pos.mpr (by positivity)

private theorem length_sq (q t : ℝ) : length q t ^ 2 = 1 + q ^ 4 * (1 + t ^ 2) :=
  Real.sq_sqrt (by positivity)

theorem branch_norm (q t : ℝ) :
    ‖branch q t‖ = q ^ 2 * Real.sqrt (1 + t ^ 2) / (1 + length q t) := by
  have h : ‖1 + I * (t : ℂ)‖ = Real.sqrt (1 + t ^ 2) := by
    apply (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [← normSq_eq_norm_sq, Real.sq_sqrt (by positivity), normSq_apply]
    simp only [add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      one_re, one_im, one_mul, mul_zero, zero_mul, sub_zero, add_zero, zero_add]
    ring
  rw [branch_eq, norm_mul, norm_real, Real.norm_eq_abs, h,
    abs_of_nonneg (div_nonneg (sq_nonneg q) (by linarith [length_pos q t])),
    div_mul_eq_mul_div]

theorem one_add_branch_norm_sq (q t : ℝ) :
    1 + ‖branch q t‖ ^ 2 = 2 * length q t / (1 + length q t) := by
  have hden : 1 + length q t ≠ 0 := by linarith [length_pos q t]
  rw [branch_norm, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp [hden]
  nlinarith only [length_sq q t]

/-- The Frobenius arguments stay in the right chart on the whole closed square. -/
theorem branch_fourth_re_lt_one {q t : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    ((branch q t) ^ 4).re < 1 := by
  have hs₀ : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hq₄ : q ^ 4 ≤ 1 := by simpa using pow_le_pow_left₀ hq.1 hq.2 4
  have ht₂ : t ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ ht.1 ht.2 2
  have hle : length q t ≤ Real.sqrt 3 := by
    apply (sq_le_sq₀ (length_pos q t).le (Real.sqrt_nonneg _)).mp
    rw [length_sq, hs₀]
    nlinarith only [mul_le_mul hq₄ (show 1 + t ^ 2 ≤ 2 by linarith) (by positivity) zero_le_one]
  have hs : ‖branch q t‖ ^ 2 ≤ 2 - Real.sqrt 3 := by
    have hc : 1 + ‖branch q t‖ ^ 2 ≤ 3 - Real.sqrt 3 := by
      rw [one_add_branch_norm_sq, div_le_iff₀ (by linarith [length_pos q t])]
      nlinarith only [hs₀, mul_nonneg (by nlinarith [Real.sqrt_nonneg (3 : ℝ), hs₀] :
        0 ≤ Real.sqrt 3 - 1) (sub_nonneg.mpr hle)]
    linarith
  have hlt : ‖branch q t‖ < 1 := by
    apply (sq_lt_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [one_pow]
    exact hs.trans_lt (by nlinarith [Real.sqrt_nonneg (3 : ℝ), hs₀])
  calc
    ((branch q t) ^ 4).re ≤ ‖branch q t ^ 4‖ := re_le_norm _
    _ < 1 := by
      rw [norm_pow]
      simpa using pow_lt_pow_left₀ hlt (norm_nonneg (branch q t)) (by decide : (4 : ℕ) ≠ 0)

/-- Cancel the branch norm against the planar Jacobian. The variable
`a` contains the unchanged factors of the graph density. -/
theorem short_weight {q t : ℝ} (hq : 0 < q) (a : ℝ) :
    (2 * q ^ 3 / (length q t * (length q t + 1) ^ 2)) *
      (1 / (‖branch q t‖ * a)) =
    2 * q / (Real.sqrt (1 + t ^ 2) * length q t * (1 + length q t) * a) := by
  by_cases ha : a = 0
  · simp [ha]
  have hN : length q t ≠ 0 := (length_pos q t).ne'
  have hN₁ : 1 + length q t ≠ 0 := by linarith [length_pos q t]
  have hN₂ : length q t + 1 ≠ 0 := by linarith [length_pos q t]
  have ht : Real.sqrt (1 + t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [branch_norm]
  field_simp [ha, hq.ne', hN, hN₁, hN₂, ht] <;> ring

end Bolza.KYBall.KYNativeZShortDensity

#print axioms Bolza.KYBall.KYNativeZShortDensity.branch_norm
#print axioms Bolza.KYBall.KYNativeZShortDensity.one_add_branch_norm_sq
#print axioms Bolza.KYBall.KYNativeZShortDensity.branch_fourth_re_lt_one
#print axioms Bolza.KYBall.KYNativeZShortDensity.short_weight
