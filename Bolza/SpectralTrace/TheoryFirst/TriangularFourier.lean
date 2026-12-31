/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelTriangularHalfTest
import Bolza.SpectralTrace.SphericalTransformData
import Bolza.SpectralTrace.SectorCountingSinc
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Fourier transform of the triangular line test (`triangular_fourier`)

For `d > 0`, the line test of `AbelTriangularHalfTest.triangular` with radius
`R = 2 * d` and coefficient `c = 1 / (4 * d ^ 2)` has, for EVERY complex spectral
parameter `r`, the closed transform

  `∫ t, triangular c R t * phase r t = (sin (d * r) / (d * r)) ^ 2`  (value `1` at `r = 0`).

This is the multiplier `a(r)` in `AbelHalfTestModelMultiplier.model_multiplier`.
At `d = 3/10` its square is exactly `SectorCountingSinc.testMultiplier r`.

The proof splits the compact support at `0` and integrates `(R ∓ t) * exp (i r t)` with
explicit antiderivatives (separately for `r = 0`). No analytic continuation is used.
-/

noncomputable section
set_option autoImplicit false

open MeasureTheory Set

namespace Bolza.SpectralTrace.TheoryFirst.TriangularFourier

open AbelTriangularHalfTest (triangular)
open SphericalTransformData (phase)

theorem coe_hasDerivAt (t : ℝ) : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id' t).ofReal_comp

theorem exp_hasDerivAt (ω : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (ω * s)) (ω * Complex.exp (ω * t)) t :=
  ((coe_hasDerivAt t).const_mul ω).cexp.congr_deriv (by ring)

private theorem continuous_exp_line (ω : ℂ) :
    Continuous (fun t : ℝ => Complex.exp (ω * t)) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

/-- The right half `∫₀^R (R - t) e^{ω t} dt` for `ω ≠ 0`. -/
theorem integral_pos_half (R : ℝ) {ω : ℂ} (hω : ω ≠ 0) :
    (∫ t in (0 : ℝ)..R, ((R : ℂ) - t) * Complex.exp (ω * t)) =
      Complex.exp (ω * R) / ω ^ 2 - R / ω - 1 / ω ^ 2 := by
  have hG (t : ℝ) : HasDerivAt
      (fun s : ℝ => ((R : ℂ) - s) * Complex.exp (ω * s) / ω + Complex.exp (ω * s) / ω ^ 2)
      (((R : ℂ) - t) * Complex.exp (ω * t)) t := by
    have h1 := ((coe_hasDerivAt t).const_sub (R : ℂ)).mul (exp_hasDerivAt ω t)
    have h2 := (h1.div_const ω).add ((exp_hasDerivAt ω t).div_const (ω ^ 2))
    refine h2.congr_deriv ?_
    rw [div_add_div _ _ hω (pow_ne_zero 2 hω), div_eq_iff (mul_ne_zero hω (pow_ne_zero 2 hω))]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => ((R : ℂ) - t) * Complex.exp (ω * t)) volume 0 R :=
    ((continuous_const.sub Complex.continuous_ofReal).mul (continuous_exp_line ω)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) hi]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  ring

/-- The left half `∫_{-R}^0 (R + t) e^{ω t} dt` for `ω ≠ 0`. -/
theorem integral_neg_half (R : ℝ) {ω : ℂ} (hω : ω ≠ 0) :
    (∫ t in (-R : ℝ)..0, ((R : ℂ) + t) * Complex.exp (ω * t)) =
      R / ω - 1 / ω ^ 2 + Complex.exp (ω * ((-R : ℝ) : ℂ)) / ω ^ 2 := by
  have hG (t : ℝ) : HasDerivAt
      (fun s : ℝ => ((R : ℂ) + s) * Complex.exp (ω * s) / ω - Complex.exp (ω * s) / ω ^ 2)
      (((R : ℂ) + t) * Complex.exp (ω * t)) t := by
    have h1 := ((coe_hasDerivAt t).const_add (R : ℂ)).mul (exp_hasDerivAt ω t)
    have h2 := (h1.div_const ω).sub ((exp_hasDerivAt ω t).div_const (ω ^ 2))
    refine h2.congr_deriv ?_
    rw [div_sub_div _ _ hω (pow_ne_zero 2 hω), div_eq_iff (mul_ne_zero hω (pow_ne_zero 2 hω))]
    ring
  have hi : IntervalIntegrable (fun t : ℝ => ((R : ℂ) + t) * Complex.exp (ω * t)) volume (-R) 0 :=
    ((continuous_const.add Complex.continuous_ofReal).mul (continuous_exp_line ω)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) hi]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  ring

/-- The right half at `ω = 0`. -/
theorem integral_pos_half_zero (R : ℝ) :
    (∫ t in (0 : ℝ)..R, ((R : ℂ) - t)) = (R : ℂ) ^ 2 / 2 := by
  have hG (t : ℝ) : HasDerivAt (fun s : ℝ => (R : ℂ) * s - (s : ℂ) * s / 2)
      ((R : ℂ) - t) t :=
    (((coe_hasDerivAt t).const_mul (R : ℂ)).sub
      (((coe_hasDerivAt t).mul (coe_hasDerivAt t)).div_const 2)).congr_deriv (by ring)
  have hi : IntervalIntegrable (fun t : ℝ => ((R : ℂ) - t)) volume 0 R :=
    (continuous_const.sub Complex.continuous_ofReal).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) hi]
  simp only [Complex.ofReal_zero]
  ring

/-- The left half at `ω = 0`. -/
theorem integral_neg_half_zero (R : ℝ) :
    (∫ t in (-R : ℝ)..0, ((R : ℂ) + t)) = (R : ℂ) ^ 2 / 2 := by
  have hG (t : ℝ) : HasDerivAt (fun s : ℝ => (R : ℂ) * s + (s : ℂ) * s / 2)
      ((R : ℂ) + t) t :=
    (((coe_hasDerivAt t).const_mul (R : ℂ)).add
      (((coe_hasDerivAt t).mul (coe_hasDerivAt t)).div_const 2)).congr_deriv (by ring)
  have hi : IntervalIntegrable (fun t : ℝ => ((R : ℂ) + t)) volume (-R) 0 :=
    (continuous_const.add Complex.continuous_ofReal).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) hi]
  simp only [Complex.ofReal_zero]
  push_cast
  ring

/-- **Triangular Fourier transform.** For `d > 0` and every complex `r`, the line test
with `R = 2 * d`, `c = 1 / (4 * d ^ 2)` has transform `(sin (d r) / (d r)) ^ 2`, with the
continuous value `1` at `d r = 0`. -/
theorem triangular_fourier {d : ℝ} (hd : 0 < d) (r : ℂ) :
    (∫ t : ℝ, (triangular (1 / (4 * d ^ 2)) (2 * d) t : ℂ) * phase r t) =
      if (d : ℂ) * r = 0 then 1 else (Complex.sin ((d : ℂ) * r) / ((d : ℂ) * r)) ^ 2 := by
  have hd' : (d : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd.ne'
  set c : ℝ := 1 / (4 * d ^ 2) with hc
  set R : ℝ := 2 * d with hR
  have hR0 : 0 < R := by rw [hR]; linarith
  have hcont : Continuous (fun t : ℝ => (triangular c R t : ℂ) * phase r t) := by
    have h1 : Continuous (fun t : ℝ => triangular c R t) := by
      unfold triangular
      fun_prop
    have h2 : Continuous (fun t : ℝ => phase r t) := by
      unfold phase
      exact continuous_exp_line (Complex.I * r)
    exact (Complex.continuous_ofReal.comp h1).mul h2
  have hsup : Function.support (fun t : ℝ => (triangular c R t : ℂ) * phase r t) ⊆
      Ioc (-R) R := by
    intro t ht
    rw [Function.mem_support] at ht
    rw [Set.mem_Ioc]
    by_contra hn
    apply ht
    have habs : R ≤ |t| := by
      rcases not_and_or.mp hn with h | h
      · rw [not_lt] at h
        rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [not_le] at h
        rw [abs_of_pos (by linarith)]
        exact h.le
    simp only [triangular, max_eq_left (sub_nonpos.mpr habs), mul_zero, Complex.ofReal_zero,
      zero_mul]
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hsup,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable (-R) 0) (hcont.intervalIntegrable 0 R)]
  have hneg : (∫ t in (-R)..0, (triangular c R t : ℂ) * phase r t) =
      (c : ℂ) * ∫ t in (-R)..0, ((R : ℂ) + t) * Complex.exp (Complex.I * r * t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le (by linarith : -R ≤ 0)] at ht
    simp only [triangular, phase]
    rw [abs_of_nonpos ht.2, max_eq_right (by linarith [ht.1] : (0 : ℝ) ≤ R - -t)]
    push_cast
    ring
  have hpos : (∫ t in (0 : ℝ)..R, (triangular c R t : ℂ) * phase r t) =
      (c : ℂ) * ∫ t in (0 : ℝ)..R, ((R : ℂ) - t) * Complex.exp (Complex.I * r * t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hR0.le] at ht
    simp only [triangular, phase]
    rw [abs_of_nonneg ht.1, max_eq_right (by linarith [ht.2] : (0 : ℝ) ≤ R - t)]
    push_cast
    ring
  rw [hneg, hpos]
  by_cases hr : r = 0
  · subst hr
    rw [if_pos (mul_zero _)]
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one]
    rw [integral_neg_half_zero, integral_pos_half_zero, hc, hR]
    push_cast
    field_simp
    try ring
  · have hω : Complex.I * r ≠ 0 := mul_ne_zero Complex.I_ne_zero hr
    rw [integral_neg_half R hω, integral_pos_half R hω, if_neg (mul_ne_zero hd' hr)]
    have hP : Complex.exp (Complex.I * r * (R : ℂ)) =
        Complex.cos (2 * ((d : ℂ) * r)) + Complex.sin (2 * ((d : ℂ) * r)) * Complex.I := by
      rw [← Complex.exp_mul_I]
      congr 1
      rw [hR]
      push_cast
      ring
    have hN : Complex.exp (Complex.I * r * ((-R : ℝ) : ℂ)) =
        Complex.cos (2 * ((d : ℂ) * r)) - Complex.sin (2 * ((d : ℂ) * r)) * Complex.I := by
      rw [show Complex.I * r * ((-R : ℝ) : ℂ) = (-(2 * ((d : ℂ) * r))) * Complex.I by
          rw [hR]; push_cast; ring,
        Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      ring
    have hcos : Complex.cos (2 * ((d : ℂ) * r)) = 1 - 2 * Complex.sin ((d : ℂ) * r) ^ 2 := by
      rw [Complex.cos_two_mul]
      linear_combination 2 * Complex.sin_sq_add_cos_sq ((d : ℂ) * r)
    rw [hP, hN, hcos]
    have key : (c : ℂ) * ((R : ℂ) / (Complex.I * r) - 1 / (Complex.I * r) ^ 2 +
          (1 - 2 * Complex.sin ((d : ℂ) * r) ^ 2 -
            Complex.sin (2 * ((d : ℂ) * r)) * Complex.I) / (Complex.I * r) ^ 2) +
        (c : ℂ) * ((1 - 2 * Complex.sin ((d : ℂ) * r) ^ 2 +
            Complex.sin (2 * ((d : ℂ) * r)) * Complex.I) / (Complex.I * r) ^ 2 -
          (R : ℂ) / (Complex.I * r) - 1 / (Complex.I * r) ^ 2) =
        (c : ℂ) * (-4 * Complex.sin ((d : ℂ) * r) ^ 2) / (Complex.I * r) ^ 2 := by
      ring
    refine key.trans ?_
    rw [mul_pow, Complex.I_sq, hc]
    push_cast
    field_simp
    try ring

/-- At `d = 3/10` the square of the transform is exactly the fourth-power sinc test. -/
theorem triangular_fourier_sq (r : ℂ) :
    (∫ t : ℝ, (triangular (1 / (4 * (3 / 10 : ℝ) ^ 2)) (2 * (3 / 10 : ℝ)) t : ℂ) *
        phase r t) ^ 2 = SectorCountingSinc.testMultiplier r := by
  rw [triangular_fourier (by norm_num : (0 : ℝ) < 3 / 10) r]
  simp only [SectorCountingSinc.testMultiplier]
  split_ifs <;> ring

end Bolza.SpectralTrace.TheoryFirst.TriangularFourier
