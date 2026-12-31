/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClassesProfile
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The line test of the radial self-convolution, in the manuscript's normalization. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTest

open MeasureTheory Set
open SigmaCapClassesProfile (halfHeight halfRadius height_nonneg)
open AbelTriangularHalfTest (triangular triangular_eq_zero)

abbrev halfTest : ℝ → ℝ := triangular halfHeight halfRadius

def lineTest (s : ℝ) : ℝ := ∫ t : ℝ, halfTest t * halfTest (s - t)

theorem halfTest_even : Function.Even halfTest := by
  intro t
  simp [halfTest, triangular]

theorem halfTest_continuous : Continuous halfTest := by
  unfold halfTest triangular
  fun_prop

theorem halfTest_bound (t : ℝ) : ‖halfTest t‖ ≤ halfHeight * halfRadius := by
  have h : 0 ≤ halfTest t := mul_nonneg height_nonneg (le_max_left _ _)
  rw [Real.norm_of_nonneg h]
  exact mul_le_mul_of_nonneg_left
    (max_le (by norm_num [halfRadius]) (sub_le_self _ (abs_nonneg t))) height_nonneg

theorem lineTest_even : Function.Even lineTest := by
  intro s
  let F : ℝ → ℝ := fun t => halfTest t * halfTest (-s - t)
  calc
    lineTest (-s) = ∫ t : ℝ, F (-t) := by
      have h := Measure.integral_comp_mul_left F (-1)
      simpa [lineTest, F] using h.symm
    _ = lineTest s := by
      apply integral_congr_ae
      filter_upwards with t
      change halfTest (-t) * halfTest (-s - -t) = halfTest t * halfTest (s - t)
      rw [halfTest_even t, show -s - -t = -(s - t) by ring, halfTest_even]

theorem lineTest_nonneg (s : ℝ) : 0 ≤ lineTest s :=
  integral_nonneg fun t => mul_nonneg
    (mul_nonneg height_nonneg (le_max_left _ _))
    (mul_nonneg height_nonneg (le_max_left _ _))

theorem lineTest_eq_zero {s : ℝ} (hs : 6 / 5 < |s|) : lineTest s = 0 := by
  have hs' : 2 * halfRadius < |s| := by
    simpa [halfRadius, show (2 : ℝ) * (2 * (3 / 10)) = 6 / 5 by norm_num] using hs
  have hzero (t : ℝ) : halfTest t * halfTest (s - t) = 0 := by
    by_cases ht : halfRadius < |t|
    · rw [halfTest, triangular_eq_zero ht, zero_mul]
    · have hb := abs_add_le t (s - t)
      rw [show t + (s - t) = s by ring] at hb
      have hst : halfRadius < |s - t| := by linarith [le_of_not_gt ht]
      rw [show halfTest (s - t) = 0 from triangular_eq_zero hst, mul_zero]
  simp [lineTest, hzero]

end Bolza.SpectralTrace.ConvolutionLineTest
