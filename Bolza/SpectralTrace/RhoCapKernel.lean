/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapNumericsKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The weighted elliptic kernel for the octahedral rotation representation. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoCapKernel

abbrev kα : ℝ → ℝ → ℝ := SigmaCapNumericsKernel.kα

def rhoKernel (x : ℝ) : ℝ :=
  (1 / 4) * (kα (Real.sqrt 2 / 2) x + kα (-(Real.sqrt 2 / 2)) x - kα 0 x) -
    (1 / 8) * kα (-1) x

theorem sqrt_two_half_lt_one : Real.sqrt 2 / 2 < 1 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_contra! h
  nlinarith [sq_nonneg (Real.sqrt 2 - 2)]

end Bolza.SpectralTrace.RhoCapKernel
