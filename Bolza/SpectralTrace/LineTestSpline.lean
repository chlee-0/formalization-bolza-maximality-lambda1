/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ConvolutionLineTestSmooth
import Bolza.SpectralTrace.SigmaCapNumerics
import Bolza.SpectralTrace.LineTestSplineCoefficients
import Bolza.SpectralTrace.LineTestSplineHalf
import Bolza.SpectralTrace.LineTestSplineIntegral
import Mathlib.Tactic.NormNum

/-! Identify the convolution line test with the cubic spline used for the sigma cap. -/

namespace Bolza.SpectralTrace.LineTestSpline

open MeasureTheory Set
open ConvolutionLineTest (lineTest)
open ConvolutionLineTestBox (box_sq d)
open ConvolutionLineTestSmooth (lineTest_eq_four_boxes)
open LineTestSplineCoefficients (spline_eq_difference)
open LineTestSplineDifference (difference trunc)
open LineTestSplineHalf (halfTest_eq_difference)
open LineTestSplineIntegral (convolve_iterate_difference)
open SigmaCapNumerics (spline cap_numeric)
open SigmaCapNumericsKernel (kσ)

theorem lineTest_eq_spline : lineTest = spline := by
  rw [lineTest_eq_four_boxes, box_sq, halfTest_eq_difference,
    convolve_iterate_difference _ 2 1 (by norm_num),
    convolve_iterate_difference _ 3 2 (by norm_num)]
  funext x
  calc
    _ = (625 / 486) * (difference^[4]) (trunc 3) x := by norm_num [d]
    _ = spline x := (spline_eq_difference x).symm

theorem cap_numeric_lineTest :
    -(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv lineTest x / Real.sinh (x / 2)) +
      (∫ x in Ioi (0 : ℝ), lineTest x * kσ x) < 911 / 1152 := by
  rw [lineTest_eq_spline]
  exact cap_numeric

end Bolza.SpectralTrace.LineTestSpline
