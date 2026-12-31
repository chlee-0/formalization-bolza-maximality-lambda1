/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SectorCountingBase
import Bolza.SpectralTrace.SectorCountingSinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SectorCountingMultiplier

open SectorCountingBase SectorCountingSinc

private theorem one_sub_sq_div_six_le_sinc (x : ℝ) (hx : 0 ≤ x) :
    1 - x ^ 2 / 6 ≤ Real.sinc x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · norm_num
  · rw [Real.sinc_of_ne_zero hx.ne', le_div_iff₀ hx]
    calc
      (1 - x ^ 2 / 6) * x = x - x ^ 3 / 6 := by ring
      _ ≤ Real.sin x := Real.sin_ge_sub_cube hx.le

private theorem one_le_sinhc (x : ℝ) (hx : 0 ≤ x) : 1 ≤ sinhc x := by
  rcases eq_or_lt_of_le hx with rfl | hx
  · simp [sinhc]
  · rw [sinhc, if_neg hx.ne', le_div_iff₀ hx, one_mul]
    exact Real.self_le_sinh_iff.mpr hx.le

/-- The lower bound for the test multiplier, including the branch below `1/4`. -/
theorem testMultiplier_lower {e A : ℝ} (hA₀ : 1 / 4 ≤ A) (hA₁ : A ≤ 10) (he : e ≤ A) :
    (1 - (3 / 10) ^ 2 * (A - 1 / 4) / 6) ^ 4 ≤ (testMultiplier (spectralParameter e)).re := by
  have hc : 0 ≤ 1 - (3 / 10) ^ 2 * (A - 1 / 4) / 6 := by nlinarith only [hA₁]
  by_cases hquarter : (1 / 4 : ℝ) ≤ e
  · rw [spectralParameter, if_pos hquarter, testMultiplier_real, Complex.ofReal_re]
    have hy : 0 ≤ (3 / 10 : ℝ) * Real.sqrt (e - 1 / 4) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    refine pow_le_pow_left₀ hc (le_trans ?_ (one_sub_sq_div_six_le_sinc _ hy)) 4
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr hquarter)]
    nlinarith only [he]
  · rw [spectralParameter, if_neg hquarter, testMultiplier_imag, Complex.ofReal_re]
    have hy : 0 ≤ (3 / 10 : ℝ) * Real.sqrt (1 / 4 - e) :=
      mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
    refine pow_le_pow_left₀ hc (le_trans ?_ (one_le_sinhc _ hy)) 4
    nlinarith only [hA₀]

theorem testMultiplier_ge_four (e : ℝ) (he : e ≤ 4) :
    (151 / 160 : ℝ) ^ 4 ≤ (testMultiplier (spectralParameter e)).re := by
  have h := testMultiplier_lower (A := 4) (by norm_num) (by norm_num) he
  convert h using 1 <;> norm_num

theorem testMultiplier_ge_ten (e : ℝ) (he : e ≤ 10) :
    (683 / 800 : ℝ) ^ 4 ≤ (testMultiplier (spectralParameter e)).re := by
  have h := testMultiplier_lower (A := 10) (by norm_num) (by norm_num) he
  convert h using 1 <;> norm_num

end Bolza.SpectralTrace.SectorCountingMultiplier
