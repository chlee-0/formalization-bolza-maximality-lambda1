/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitRadialGap

open Set

def gap (r : ℝ) : ℝ := r - r⁻¹

def radius (t : ℝ) : ℝ := (t + Real.sqrt (t ^ 2 + 4)) / 2

theorem radius_continuous : Continuous radius :=
  (continuous_id.add (Real.continuous_sqrt.comp ((continuous_id.pow 2).add continuous_const))).div_const 2

theorem gap_nonneg {r : ℝ} (hr : 1 ≤ r) : 0 ≤ gap r := by
  have hi : r⁻¹ ≤ 1 := by simpa only [inv_one] using inv_anti₀ zero_lt_one hr
  exact sub_nonneg.mpr (hi.trans hr)

theorem gap_strictMono : StrictMonoOn gap (Ioi 0) := by
  intro r hr s _ hrs
  have hi := inv_anti₀ (show 0 < r from hr) hrs.le
  change r - r⁻¹ < s - s⁻¹
  linarith only [hrs, hi]

theorem radius_ge_one {t : ℝ} (ht : 0 ≤ t) : 1 ≤ radius t := by
  have hs : 2 ≤ Real.sqrt (t ^ 2 + 4) := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg t]
  unfold radius
  linarith only [ht, hs]

private theorem radius_square (t : ℝ) : radius t ^ 2 = t * radius t + 1 := by
  have hs := Real.sq_sqrt (show 0 ≤ t ^ 2 + 4 by positivity)
  unfold radius
  nlinarith only [hs]

theorem gap_radius {t : ℝ} (ht : 0 ≤ t) : gap (radius t) = t := by
  have hne : radius t ≠ 0 := (zero_lt_one.trans_le (radius_ge_one ht)).ne'
  have h : (gap (radius t) - t) * radius t = 0 := by
    calc
      _ = radius t ^ 2 - (radius t)⁻¹ * radius t - t * radius t := by unfold gap; ring
      _ = _ := by
        rw [inv_mul_cancel₀ hne]
        linarith only [radius_square t]
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hne)

theorem radius_gap {r : ℝ} (hr : 1 ≤ r) : radius (gap r) = r :=
  gap_strictMono.injOn (zero_lt_one.trans_le (radius_ge_one (gap_nonneg hr)))
    (zero_lt_one.trans_le hr) (gap_radius (gap_nonneg hr))

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitRadialGap
