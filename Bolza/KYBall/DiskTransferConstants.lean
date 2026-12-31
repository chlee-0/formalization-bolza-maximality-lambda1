/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.DiskTransferConstants

open Real

theorem cosh_one_gt_three_halves : (3 / 2 : ℝ) < cosh 1 := by
  rw [cosh_eq]
  linarith only [exp_one_gt_d9, exp_neg_one_gt_d9]

theorem unit_disk_area_pos : 0 < 2 * π * (cosh 1 - 1) :=
  mul_pos (by positivity) (by linarith only [cosh_one_gt_three_halves])

private theorem area_sqrt_lower : (5 / 3 : ℝ) ≤ √(2 * π * (cosh 1 - 1)) := by
  have harea : (5 / 3 : ℝ) ^ 2 ≤ 2 * π * (cosh 1 - 1) := by
    calc
      (5 / 3 : ℝ) ^ 2 ≤ π := by linarith only [pi_gt_three]
      _ = 2 * π * (1 / 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [cosh_one_gt_three_halves])
        (by positivity)
  simpa only [sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)] using sqrt_le_sqrt harea

private theorem flux_sqrt_lower : (10 / 3 : ℝ) ≤ 2 * √π := by
  have h : (5 / 3 : ℝ) ^ 2 ≤ π := by linarith only [pi_gt_three]
  have hs : (5 / 3 : ℝ) ≤ √π := by
    simpa only [sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)] using sqrt_le_sqrt h
  linarith only [hs]

/-- The two numerical coefficients in KY's disk-transfer estimate. -/
theorem disk_transfer_rounding {L LΔ : ℝ} (hL : 0 ≤ L) (hLΔ : 0 ≤ LΔ) :
    L / √(2 * π * (cosh 1 - 1)) + LΔ / (2 * √π) ≤
      (6 / 10) * L + (3 / 10) * LΔ := by
  apply add_le_add
  · apply (div_le_iff₀ (sqrt_pos.2 unit_disk_area_pos)).2
    calc
      L = (6 / 10) * L * (5 / 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left area_sqrt_lower (by positivity)
  · apply (div_le_iff₀ (mul_pos (by norm_num) (sqrt_pos.2 pi_pos))).2
    calc
      LΔ = (3 / 10) * LΔ * (10 / 3) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left flux_sqrt_lower (by positivity)

end Bolza.KYBall.DiskTransferConstants
