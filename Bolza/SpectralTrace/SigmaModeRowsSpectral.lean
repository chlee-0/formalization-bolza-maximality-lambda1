/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SectorCountingBase
import Mathlib.Tactic.Ring

/-! The spectral parameter gives the strong eigenvalue on both branches. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaModeRowsSpectral

open SectorCountingBase (spectralParameter)

theorem spectral_eq (e : ℝ) : 1 / 4 + spectralParameter e ^ 2 = (e : ℂ) := by
  unfold spectralParameter
  split
  · rename_i he
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_nonneg.mpr he)]
    push_cast <;> ring
  · rename_i he
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
      Real.sq_sqrt (sub_nonneg.mpr (le_of_not_ge he))]
    push_cast <;> ring

end Bolza.SpectralTrace.SigmaModeRowsSpectral
