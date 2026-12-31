/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineTestSplineDifference
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The triangular half-test is the second difference of a truncated linear function. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineTestSplineHalf

open ConvolutionLineTest (halfTest)
open ConvolutionLineTestBox (d)
open LineTestSplineDifference

private theorem tent_eq_difference (x : ℝ) :
    max 0 (2 * d - |x|) = (difference^[2]) (trunc 1) x := by
  rw [difference_twice]
  simp only [trunc, pow_one]
  have hd : 0 ≤ d := by norm_num [d]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, max_eq_right hx, max_eq_right (by linarith : 0 ≤ x + 2 * d)]
    rcases le_total x (2 * d) with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h)]
      ring
  · rw [abs_of_nonpos hx, max_eq_left hx, max_eq_left (by linarith : x - 2 * d ≤ 0)]
    rcases le_total (-x) (2 * d) with h | h
    · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right (by linarith : 0 ≤ x + 2 * d)]
      ring
    · rw [max_eq_left (sub_nonpos.mpr h), max_eq_left (by linarith : x + 2 * d ≤ 0)]
      ring

theorem halfTest_eq_difference :
    halfTest = fun x => (25 / 9) * (difference^[2]) (trunc 1) x := by
  funext x
  change (1 / (4 * (3 / 10 : ℝ) ^ 2)) * max 0 (2 * d - |x|) = _
  rw [tent_eq_difference, show (1 : ℝ) / (4 * (3 / 10) ^ 2) = 25 / 9 by norm_num]

end Bolza.SpectralTrace.LineTestSplineHalf
