/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineExclusion
import Bolza.SpectralTrace.LineTestSpline
import Batteries.Tactic.OpenPrivate

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineSplineCap

open MeasureTheory Set
open ConvolutionLineTest (lineTest)
open private cosh_three_fifths cosh_six_fifths
  from Bolza.SpectralTrace.SigmaCapNumericsKernel

/-- The scalar sign bound on the same convolution test as the orbital cap. -/
theorem sign_cap_lineTest :
    -(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv lineTest x / Real.sinh (x / 2)) +
      (∫ x in Ioi (0 : ℝ), lineTest x * LineExclusion.lineKernel (-1) x) < 911 / 1152 := by
  rw [LineTestSpline.lineTest_eq_spline]
  exact LineExclusion.sign_cap SigmaCapNumerics.spline _
    SigmaCapNumerics.spline_contDiff.continuous SigmaCapNumerics.spline_nonneg
    (fun _ h => SigmaCapNumerics.spline_eq_zero h) SigmaCapNumerics.integral_spline_Ioc_half
    SigmaCapNumerics.identity_bound cosh_six_fifths.le cosh_three_fifths.le

set_option pp.fullNames true in
#print axioms sign_cap_lineTest

end Bolza.SpectralTrace.LineSplineCap
