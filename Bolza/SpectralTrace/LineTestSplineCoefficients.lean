/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineTestSplineDifference
import Bolza.SpectralTrace.SigmaCapNumericsSpline
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Expansion of the fourth difference in the cubic spline formula. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineTestSplineCoefficients

open ConvolutionLineTestBox (d)
open LineTestSplineDifference
open SigmaCapNumericsSpline (spline spline_eq_trunc)

private theorem difference_four (f : ℝ → ℝ) (x : ℝ) :
    (difference^[4]) f x =
      f (x + 4 * d) - 4 * f (x + 2 * d) + 6 * f x - 4 * f (x - 2 * d) + f (x - 4 * d) := by
  change (difference^[2]) ((difference^[2]) f) x = _
  simp only [difference_twice]
  rw [show x + 2 * d + 2 * d = x + 4 * d by ring, add_sub_cancel_right, sub_add_cancel,
    show x - 2 * d - 2 * d = x - 4 * d by ring]
  ring

theorem spline_eq_difference (x : ℝ) :
    spline x = (625 / 486) * (difference^[4]) (trunc 3) x := by
  rw [spline_eq_trunc, difference_four]
  norm_num [trunc, d] <;> ring

end Bolza.SpectralTrace.LineTestSplineCoefficients
