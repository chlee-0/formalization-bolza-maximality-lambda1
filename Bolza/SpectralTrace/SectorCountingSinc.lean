/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc

/-!
# The fourth-power sinc multiplier on the spectral axes

The transform formula and its admissibility for Selberg’s identity
belong to the trace formula step.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SectorCountingSinc

/-- The complex test at scale `d = 3/10`, with its value at zero filled in. -/
def testMultiplier (r : ℂ) : ℂ :=
  let z := ((3 / 10 : ℝ) : ℂ) * r
  if z = 0 then 1 else (Complex.sin z / z) ^ 4

/-- The value of the normalized sine quotient on the imaginary axis. -/
def sinhc (x : ℝ) : ℝ := if x = 0 then 1 else Real.sinh x / x

theorem testMultiplier_real (x : ℝ) :
    testMultiplier (x : ℂ) = ((Real.sinc ((3 / 10) * x) ^ 4 : ℝ) : ℂ) := by
  let y : ℝ := (3 / 10) * x
  change testMultiplier (x : ℂ) = ((Real.sinc y ^ 4 : ℝ) : ℂ)
  unfold testMultiplier
  rw [← Complex.ofReal_mul]
  change (if (y : ℂ) = 0 then 1 else (Complex.sin (y : ℂ) / (y : ℂ)) ^ 4) = _
  by_cases hy : y = 0
  · simp [hy]
  · rw [if_neg (Complex.ofReal_ne_zero.mpr hy), Real.sinc_of_ne_zero hy,
      Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sin]

theorem testMultiplier_imag (x : ℝ) :
    testMultiplier ((x : ℂ) * Complex.I) = ((sinhc ((3 / 10) * x) ^ 4 : ℝ) : ℂ) := by
  let y : ℝ := (3 / 10) * x
  change testMultiplier ((x : ℂ) * Complex.I) = ((sinhc y ^ 4 : ℝ) : ℂ)
  unfold testMultiplier
  simp only [← mul_assoc, ← Complex.ofReal_mul]
  change (if (y : ℂ) * Complex.I = 0 then 1
    else (Complex.sin ((y : ℂ) * Complex.I) / ((y : ℂ) * Complex.I)) ^ 4) = _
  by_cases hy : y = 0
  · simp [hy, sinhc]
  · have hz : (y : ℂ) * Complex.I ≠ 0 :=
      mul_ne_zero (Complex.ofReal_ne_zero.mpr hy) Complex.I_ne_zero
    rw [if_neg hz, Complex.sin_mul_I, mul_div_mul_right _ _ Complex.I_ne_zero,
      sinhc, if_neg hy, Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sinh]

theorem testMultiplier_nonneg_real (x : ℝ) : 0 ≤ (testMultiplier (x : ℂ)).re := by
  rw [testMultiplier_real, Complex.ofReal_re]
  exact Even.pow_nonneg (show Even (4 : ℕ) from ⟨2, rfl⟩) _

theorem testMultiplier_nonneg_imag (x : ℝ) : 0 ≤ (testMultiplier ((x : ℂ) * Complex.I)).re := by
  rw [testMultiplier_imag, Complex.ofReal_re]
  exact Even.pow_nonneg (show Even (4 : ℕ) from ⟨2, rfl⟩) _

end Bolza.SpectralTrace.SectorCountingSinc
