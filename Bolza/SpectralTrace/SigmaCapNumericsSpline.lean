/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring

/-! The centered cubic spline at the manuscript scale (2d = 3/5). -/

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.SigmaCapNumericsSpline

def core (x : ℝ) : ℝ := 10 / 9 - (125 / 27) * x ^ 2 + (625 / 162) * x ^ 3

def edge (x : ℝ) : ℝ := (625 / 486) * (6 / 5 - x) ^ 3

/-- The centered cubic B-spline, with mass scaling (1/(2d)). -/
def spline (x : ℝ) : ℝ :=
  if |x| ≤ 3 / 5 then core |x| else if |x| ≤ 6 / 5 then edge |x| else 0

theorem spline_even : Function.Even spline := by
  intro x
  simp [spline]

theorem spline_core {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3 / 5) : spline x = core x := by
  simp [spline, abs_of_nonneg hx, h]

theorem spline_edge {x : ℝ} (hx : 3 / 5 ≤ x) (h : x ≤ 6 / 5) : spline x = edge x := by
  have hx0 : 0 ≤ x := by linarith
  rcases eq_or_lt_of_le hx with rfl | hlt
  · norm_num [spline, core, edge]
  · simp [spline, abs_of_nonneg hx0, not_le_of_gt hlt, h]

theorem spline_eq_zero {x : ℝ} (hx : 6 / 5 ≤ |x|) : spline x = 0 := by
  have hn : ¬ |x| ≤ (3 : ℝ) / 5 := by linarith
  rcases eq_or_lt_of_le hx with he | hl
  · rw [spline, if_neg hn, ← he, if_pos le_rfl]
    norm_num [edge]
  · simp [spline, hn, not_le_of_gt hl]

theorem spline_nonneg (x : ℝ) : 0 ≤ spline x := by
  by_cases h : |x| ≤ (3 : ℝ) / 5
  · rw [spline, if_pos h]
    have ht : 0 ≤ 1 - |x| / (3 / 5 : ℝ) := by linarith
    calc
      0 ≤ 5 / 18 + (25 / 18) * (3 / 5 - |x|) * (1 + |x| / (3 / 5) * (1 - |x| / (3 / 5))) := by
        have hd : 0 ≤ (3 : ℝ) / 5 - |x| := sub_nonneg.mpr h
        positivity
      _ = core |x| := by unfold core; ring
  · rw [spline, if_neg h]
    split_ifs with h'
    · have hd : 0 ≤ (6 : ℝ) / 5 - |x| := sub_nonneg.mpr h'
      unfold edge
      positivity
    · exact le_rfl

/-- Truncated-power representation, used to match both derivatives at the knots. -/
theorem spline_eq_trunc (x : ℝ) :
    spline x = (625 / 486) * (max 0 (x + 6 / 5) ^ 3 - 4 * max 0 (x + 3 / 5) ^ 3 +
      6 * max 0 x ^ 3 - 4 * max 0 (x - 3 / 5) ^ 3 + max 0 (x - 6 / 5) ^ 3) := by
  by_cases h0 : 0 ≤ x
  · by_cases h1 : x ≤ 3 / 5
    · rw [spline_core h0 h1]
      rw [max_eq_right (by linarith : 0 ≤ x + 6 / 5),
        max_eq_right (by linarith : 0 ≤ x + 3 / 5), max_eq_right h0,
        max_eq_left (by linarith : x - 3 / 5 ≤ 0), max_eq_left (by linarith : x - 6 / 5 ≤ 0)]
      unfold core
      ring
    · by_cases h2 : x ≤ 6 / 5
      · rw [spline_edge (le_of_not_ge h1) h2]
        rw [max_eq_right (by linarith : 0 ≤ x + 6 / 5),
          max_eq_right (by linarith : 0 ≤ x + 3 / 5), max_eq_right h0,
          max_eq_right (by linarith : 0 ≤ x - 3 / 5), max_eq_left (by linarith : x - 6 / 5 ≤ 0)]
        unfold edge
        ring
      · rw [spline_eq_zero (by rw [abs_of_nonneg h0]; exact le_of_not_ge h2)]
        rw [max_eq_right (by linarith : 0 ≤ x + 6 / 5),
          max_eq_right (by linarith : 0 ≤ x + 3 / 5), max_eq_right h0,
          max_eq_right (by linarith : 0 ≤ x - 3 / 5), max_eq_right (by linarith : 0 ≤ x - 6 / 5)]
        ring
  · have hx : x ≤ 0 := le_of_not_ge h0
    by_cases h1 : -(3 / 5) ≤ x
    · rw [← spline_even x, spline_core (by linarith : 0 ≤ -x) (by linarith : -x ≤ 3 / 5)]
      rw [max_eq_right (by linarith : 0 ≤ x + 6 / 5),
        max_eq_right (by linarith : 0 ≤ x + 3 / 5), max_eq_left hx,
        max_eq_left (by linarith : x - 3 / 5 ≤ 0), max_eq_left (by linarith : x - 6 / 5 ≤ 0)]
      unfold core
      ring
    · by_cases h2 : -(6 / 5) ≤ x
      · rw [← spline_even x, spline_edge (by linarith : 3 / 5 ≤ -x) (by linarith : -x ≤ 6 / 5)]
        rw [max_eq_right (by linarith : 0 ≤ x + 6 / 5),
          max_eq_left (by linarith : x + 3 / 5 ≤ 0), max_eq_left hx,
          max_eq_left (by linarith : x - 3 / 5 ≤ 0), max_eq_left (by linarith : x - 6 / 5 ≤ 0)]
        unfold edge
        ring
      · rw [spline_eq_zero (by rw [abs_of_nonpos hx]; linarith)]
        rw [max_eq_left (by linarith : x + 6 / 5 ≤ 0),
          max_eq_left (by linarith : x + 3 / 5 ≤ 0), max_eq_left hx,
          max_eq_left (by linarith : x - 3 / 5 ≤ 0), max_eq_left (by linarith : x - 6 / 5 ≤ 0)]
        ring

theorem spline_eq_trunc_fun : spline = fun x =>
    (625 / 486) * (max 0 (x + 6 / 5) ^ 3 - 4 * max 0 (x + 3 / 5) ^ 3 +
      6 * max 0 x ^ 3 - 4 * max 0 (x - 3 / 5) ^ 3 + max 0 (x - 6 / 5) ^ 3) :=
  funext spline_eq_trunc

theorem spline_continuous : Continuous spline := by
  rw [spline_eq_trunc_fun]
  fun_prop

end Bolza.SpectralTrace.SigmaCapNumericsSpline
