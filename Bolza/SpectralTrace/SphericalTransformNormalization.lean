/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SphericalTransformData
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Real.Sqrt

noncomputable section

open Bolza.SpectralTrace.SphericalTransformData
open scoped UpperHalfPlane

namespace Bolza.SpectralTrace.SphericalTransformNormalization

private theorem exp_half_sq (t : ℝ) : Real.exp (t / 2) ^ 2 = Real.exp t := by
  rw [pow_two, ← Real.exp_add, show t / 2 + t / 2 = t by ring]

/-- At `i`, the inverse substitution is exactly `x = u sqrt(y)`, `y = exp t`. -/
theorem logChart_at_I (u t : ℝ) :
    logChart UpperHalfPlane.I (u, t) = (u * Real.sqrt (Real.exp t), Real.exp t) := by
  have hsqrt : Real.sqrt (Real.exp t) = Real.exp (t / 2) := by
    rw [← exp_half_sq t, Real.sqrt_sq (Real.exp_nonneg _)]
  simp [logChart, hsqrt]

/-- The substitution at `i` written in terms of the original positive height. -/
theorem logChart_inverse_at_I (x y : ℝ) (hy : 0 < y) :
    logChart UpperHalfPlane.I (x / Real.sqrt y, Real.log y) = (x, y) := by
  rw [logChart_at_I, Real.exp_log hy, div_mul_cancel₀ x (Real.sqrt_pos.2 hy).ne']

private theorem argument_logChart (z : ℍ) (p : ℝ × ℝ) :
    (((logChart z p).1 - z.re) ^ 2 + ((logChart z p).2 - z.im) ^ 2) /
      (z.im * (logChart z p).2) = abelArgument p.1 p.2 := by
  simp only [logChart, add_sub_cancel_left, abelArgument, Real.cosh_eq, Real.exp_neg]
  rw [mul_pow, mul_pow, exp_half_sq]
  field_simp [z.im_pos.ne', (Real.exp_pos p.2).ne'] <;> ring

private theorem exp_cpow_spectral (r : ℂ) (t : ℝ) :
    (Real.exp t : ℂ) ^ (1 / 2 + Complex.I * r) =
      (Real.exp (t / 2) : ℂ) * phase r t := by
  rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'),
    ← Complex.ofReal_log (Real.exp_nonneg t), Real.log_exp, phase,
    Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem jacobian_mul_density (y t : ℝ) (hy : 0 < y) :
    (y ^ 2 * Real.exp (t / 2) * Real.exp t) * (((y * Real.exp t) ^ 2)⁻¹) =
      (Real.exp (t / 2))⁻¹ := by
  simp only [← exp_half_sq t]
  field_simp [hy.ne', (Real.exp_pos (t / 2)).ne'] <;> ring

private theorem weighted_power (y t : ℝ) (hy : 0 < y) (r : ℂ) :
    (y ^ 2 * Real.exp (t / 2) * Real.exp t) •
        (((y * Real.exp t) ^ 2)⁻¹ •
          (((y * Real.exp t : ℝ) : ℂ) ^ (1 / 2 + Complex.I * r))) =
      (y : ℂ) ^ (1 / 2 + Complex.I * r) * phase r t := by
  rw [smul_smul, jacobian_mul_density y t hy, Complex.real_smul, Complex.ofReal_inv,
    Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hy.le (Real.exp_nonneg t), exp_cpow_spectral]
  field_simp [Complex.ofReal_ne_zero.mpr (Real.exp_pos (t / 2)).ne'] <;> ring

/-- The native density and the triangular Jacobian cancel the real half-power.
The only `t`-dependent factor from the model power is `exp(i r t)`. -/
theorem planarIntegrand_logChart (Φ : ℝ → ℝ) (r : ℂ) (z : ℍ) (p : ℝ × ℝ) :
    (z.im ^ 2 * Real.exp (p.2 / 2) * Real.exp p.2) •
        planarIntegrand Φ r z (logChart z p) =
      transformedIntegrand Φ r p * modelPower r z := by
  unfold planarIntegrand
  rw [argument_logChart]
  calc
    _ = (Φ (abelArgument p.1 p.2) : ℂ) *
        ((z.im ^ 2 * Real.exp (p.2 / 2) * Real.exp p.2) •
          ((((z.im * Real.exp p.2) ^ 2)⁻¹) •
            (((z.im * Real.exp p.2 : ℝ) : ℂ) ^ (1 / 2 + Complex.I * r)))) := by
      simp only [logChart, Complex.real_smul]
      ring
    _ = _ := by
      rw [weighted_power z.im p.2 z.im_pos r]
      unfold transformedIntegrand modelPower
      ring

end Bolza.SpectralTrace.SphericalTransformNormalization
