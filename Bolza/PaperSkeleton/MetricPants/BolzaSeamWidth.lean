/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.Distance
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The numerical width comparison for the equilateral reference seam. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.BolzaSeamWidth

/-- The two inward bands of width `9/16` fit below the reference
common perpendicular. The premise is the equilateral hexagon cosine law. -/
theorem two_width_lt {d : ℝ} (hd0 : 0 ≤ d) (hd : Real.cosh d = BolzaFN.D) :
    2 * (9 / 16 : ℝ) < d := by
  let x := Real.exp (9 / 8)
  have hx : 1 ≤ x := Real.one_le_exp_iff.mpr (by norm_num)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hpow : x ^ 8 = Real.exp 1 ^ 9 := by
    unfold x
    rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]
    norm_num
  have hpow_lt : x ^ 8 < (309 / 100 : ℝ) ^ 8 := by
    rw [hpow]
    calc
      Real.exp 1 ^ 9 < (2.7182818286 : ℝ) ^ 9 :=
        pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
      _ < (309 / 100 : ℝ) ^ 8 := by norm_num
  have hx_upper : x < 309 / 100 := by
    by_contra! h
    exact (not_le_of_gt hpow_lt) (pow_le_pow_left₀ (by norm_num) h 8)
  have hprod : 0 < x * (309 / 100 : ℝ) - 1 := by linarith only [hx]
  have hdiff : (309 / 100 : ℝ) + (309 / 100 : ℝ)⁻¹ - (x + x⁻¹) =
      ((309 / 100 : ℝ) - x) * (x * (309 / 100 : ℝ) - 1) / (x * (309 / 100 : ℝ)) := by
    field_simp [hx0.ne'] <;> ring
  have hsum : x + x⁻¹ < (309 / 100 : ℝ) + (309 / 100 : ℝ)⁻¹ := by
    apply sub_pos.mp
    rw [hdiff]
    exact div_pos (mul_pos (sub_pos.mpr hx_upper) hprod) (mul_pos hx0 (by norm_num))
  have hs : (1.414 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hcosh : Real.cosh (9 / 8) < Real.cosh d := by
    rw [hd, BolzaFN.D, Real.cosh_eq, Real.exp_neg]
    change (x + x⁻¹) / 2 < 1 + Real.sqrt 2 / 2
    norm_num at hsum
    linarith only [hsum, hs]
  have h := Real.cosh_lt_cosh.mp hcosh
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 8), abs_of_nonneg hd0] at h
  convert h using 1 <;> norm_num

end Bolza.PaperSkeleton.MetricPants.BolzaSeamWidth

#print axioms Bolza.PaperSkeleton.MetricPants.BolzaSeamWidth.two_width_lt
