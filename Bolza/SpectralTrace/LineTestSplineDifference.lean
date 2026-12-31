/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ConvolutionLineTestBox
import Mathlib.Tactic.Ring

/-! Central differences at the box radius. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineTestSplineDifference

open ConvolutionLineTestBox (d)

def trunc (n : ℕ) (x : ℝ) : ℝ := max 0 x ^ n

def difference (f : ℝ → ℝ) (x : ℝ) : ℝ := f (x + d) - f (x - d)

theorem difference_twice (f : ℝ → ℝ) (x : ℝ) :
    (difference^[2]) f x = f (x + 2 * d) - 2 * f x + f (x - 2 * d) := by
  change (f (x + d + d) - f (x + d - d)) - (f (x - d + d) - f (x - d - d)) = _
  rw [show x + d + d = x + 2 * d by ring, add_sub_cancel_right, sub_add_cancel,
    show x - d - d = x - 2 * d by ring]
  ring

end Bolza.SpectralTrace.LineTestSplineDifference
