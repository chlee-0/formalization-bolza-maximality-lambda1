/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace Bolza.KYBall.FinalAlgebraMinimum

private theorem minimum_at_break {r s : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 9 / 100) (hs0 : 0 ≤ s) (hs : s ≤ 3 / 10) :
    (35 / 1000 - 17 / 60 * r) * r ≤
      (345 / 1000 - 155 / 100 * r - 35 / 100 * s) * r - 222 / 100 * s ^ 2 +
        84 / 25 * max 0 (s - 5 * r / 6) - 31 / 10 * (1 / 10 - r) * max s r := by
  let q : ℝ := 5 * r / 6
  have hqr : q ≤ r := by dsimp [q]; linarith only [hr0]
  change (35 / 1000 - 17 / 60 * r) * r ≤
    (345 / 1000 - 155 / 100 * r - 35 / 100 * s) * r - 222 / 100 * s ^ 2 +
      84 / 25 * max 0 (s - q) - 31 / 10 * (1 / 10 - r) * max s r
  by_cases hsq : s ≤ q
  · rw [max_eq_right (hsq.trans hqr), max_eq_left (sub_nonpos.mpr hsq), mul_zero, add_zero]
    have hFactor : 0 ≤ 35 / 100 * r + 222 / 100 * (q + s) := by
      dsimp [q]
      linarith only [hr0, hs0]
    have hDrop := mul_nonneg (sub_nonneg.mpr hsq) hFactor
    dsimp [q] at hDrop
    nlinarith only [hDrop]
  · have hqs : q ≤ s := le_of_lt (lt_of_not_ge hsq)
    rw [max_eq_right (sub_nonneg.mpr hqs)]
    have hMax : max s r ≤ r + (s - q) :=
      max_le (by linarith only [hqr]) (by linarith only [hqs])
    have hCoeff : 0 ≤ 31 / 10 * (1 / 10 - r) := by linarith only [hr]
    have hPenalty := mul_le_mul_of_nonneg_left hMax hCoeff
    have hSlope : 0 ≤ 84 / 25 - 35 / 100 * r - 222 / 100 * (s + q) -
        31 / 10 * (1 / 10 - r) := by
      linarith only [hr0, hr, hs, hqs.trans hs]
    have hRise := mul_nonneg (sub_nonneg.mpr hqs) hSlope
    dsimp [q] at hRise hPenalty
    change _ ≤ (345 / 1000 - 155 / 100 * r - 35 / 100 * s) * r -
      222 / 100 * s ^ 2 + 84 / 25 * (s - 5 * r / 6) -
      31 / 10 * (1 / 10 - r) * max s r
    nlinarith only [hRise, hPenalty]

/-- The break at `s = 5r/6` leaves at least `0.0095 r` after the source's subtraction. -/
theorem minimum_margin {r s : ℝ}
    (hr0 : 0 ≤ r) (hr : r ≤ 9 / 100) (hs0 : 0 ≤ s) (hs : s ≤ 3 / 10) :
    95 / 10000 * r ≤
      (345 / 1000 - 155 / 100 * r - 35 / 100 * s) * r - 222 / 100 * s ^ 2 +
        84 / 25 * max 0 (s - 5 * r / 6) - 31 / 10 * (1 / 10 - r) * max s r := by
  apply le_trans _ (minimum_at_break hr0 hr hs0 hs)
  have hCoeff : 0 ≤ 35 / 1000 - 17 / 60 * r - 95 / 10000 := by linarith only [hr]
  nlinarith only [mul_nonneg hCoeff hr0]

end Bolza.KYBall.FinalAlgebraMinimum
