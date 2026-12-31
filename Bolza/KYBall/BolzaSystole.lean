/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.R2TriangleMap.TauCetiR2
import Bolza.ThinPartCollar

/-! The strict displacement margin used for the embedded disks in KY. -/

namespace Bolza.KYBall.BolzaSystole

private theorem cosh_seven_fifths_lt : Real.cosh (7 / 5) < (12 / 5 : ℝ) := by
  have hp := (ThinPartCollar.exp_bounds (7 / 10) (by norm_num)).2
  have hn := (ThinPartCollar.exp_bounds (-7 / 10) (by norm_num)).2
  norm_num [Finset.sum_range_succ] at hp hn
  have hp' : Real.exp (7 / 10) ≤ (21 / 10 : ℝ) := by linarith only [hp]
  have hn' : Real.exp (-7 / 10) ≤ (1 / 2 : ℝ) := by linarith only [hn]
  have hp₂ := pow_le_pow_left₀ (Real.exp_pos (7 / 10)).le hp' 2
  have hn₂ := pow_le_pow_left₀ (Real.exp_pos (-7 / 10)).le hn' 2
  have hd (x : ℝ) : Real.exp (x + x) = Real.exp x ^ 2 := by rw [Real.exp_add, pow_two]
  rw [Real.cosh_eq, show (7 / 5 : ℝ) = 7 / 10 + 7 / 10 by norm_num,
    show -(7 / 10 + 7 / 10 : ℝ) = -7 / 10 + -7 / 10 by norm_num, hd, hd]
  linarith only [hp₂, hn₂]

theorem systole_gt_273_div_100 : (273 / 100 : ℝ) < WPNativeBolzaEvaluation.systole := by
  have harg : 1 < 1 + Real.sqrt 2 := by linarith [WPNativeBolzaEvaluation.sqrt_two_lower]
  have hcosh := cosh_seven_fifths_lt.trans
    (show (12 / 5 : ℝ) < 1 + Real.sqrt 2 by
      linarith [WPNativeBolzaEvaluation.sqrt_two_lower])
  rw [← Real.cosh_arcosh harg.le, Real.cosh_lt_cosh,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 5),
    abs_of_pos (Real.arcosh_pos harg)] at hcosh
  unfold WPNativeBolzaEvaluation.systole
  linarith only [hcosh]

end Bolza.KYBall.BolzaSystole
