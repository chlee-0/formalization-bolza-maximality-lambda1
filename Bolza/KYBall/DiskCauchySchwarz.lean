/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.DiskCauchySchwarz

open MeasureTheory Set

variable {X : Type*} [MeasurableSpace X]

/-- Cauchy–Schwarz with the constant function on a finite measure space. -/
theorem abs_integral_le {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : MemLp f 2 μ) :
    |∫ x, f x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(μ.real univ) := by
  have hconst : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  have hh := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa using hf : MemLp f (ENNReal.ofReal 2) μ)
    (by simpa using hconst : MemLp (fun _ : X => (1 : ℝ)) (ENNReal.ofReal 2) μ)
  calc
    |∫ x, f x ∂μ| ≤ ∫ x, ‖f x‖ ∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
    _ ≤ _ := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      simpa [Real.rpow_two, Real.norm_eq_abs, one_div] using hh

/-- Cauchy–Schwarz on a finite-area set, using the ambient square integral. -/
theorem abs_setIntegral_le {μ : Measure X} {s : Set X} {f : X → ℝ}
    (hs : μ s ≠ ⊤) (hf : MemLp f 2 μ) :
    |∫ x in s, f x ∂μ| ≤ √(∫ x, f x ^ 2 ∂μ) * √(μ.real s) := by
  let ν := μ.restrict s
  letI finiteRestriction : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hs
  have hlocal : |∫ x in s, f x ∂μ| ≤ √(∫ x, f x ^ 2 ∂ν) * √(μ.real s) := by
    simpa only [measureReal_def, ν, Measure.restrict_apply_univ] using
      (abs_integral_le (μ := ν) (hf.mono_measure Measure.restrict_le_self))
  have hsq : (∫ x, f x ^ 2 ∂ν) ≤ ∫ x, f x ^ 2 ∂μ :=
    integral_mono_measure Measure.restrict_le_self (ae_of_all _ fun x => sq_nonneg (f x))
      hf.integrable_sq
  exact hlocal.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hsq) (Real.sqrt_nonneg _))

end Bolza.KYBall.DiskCauchySchwarz
