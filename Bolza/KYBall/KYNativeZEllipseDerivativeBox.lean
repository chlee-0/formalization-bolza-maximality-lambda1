/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZComplexEulerTail
import Bolza.KYBall.KYNativeZSeriesBox
import Bolza.KYBall.KYNativeZSeriesCoefficients

/-! Enclose the derivatives of the two KY Euler functions by differentiating
the seven-term polynomial and bounding the shifted Euler remainder. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseDerivativeBox

open Finset Polynomial
open S33PsiRoundedComplex (ComplexBox)
open S33PsiDyadicRounding (roundOut contains_roundOut)
open KYNativeZSeriesBox (horner hornerBox widen horner_contains widen_contains)
open KYNativeZSeriesCoefficients (lower upper)
open KYNativeZComplexEulerTail (remainder_le)
open KYInverseSchwarzRows (lowerEuler upperEuler)
open ThinPartVertexEulerIntegral (euler euler_hasDerivAt_shift)

private def lowerTerms : List ℚ :=
  [lower 1, 2 * lower 2, 3 * lower 3, 4 * lower 4, 5 * lower 5, 6 * lower 6]

private def upperTerms : List ℚ :=
  [upper 1, 2 * upper 2, 3 * upper 3, 4 * upper 4, 5 * upper 5, 6 * upper 6]

private def error (a r : ℚ) : ℚ :=
  let tail := a * r ^ 6 * (7 + r / (1 - r)) / (1 - r)
  (roundOut ⟨tail, tail⟩).hi

private theorem error_le {a r : ℚ} (ha : 0 ≤ (a : ℝ)) (hr₀ : 0 ≤ (r : ℝ))
    (hr : (r : ℝ) < 1) :
    7 * (a : ℝ) * (r : ℝ) ^ 6 / (1 - (r : ℝ)) ≤ (error a r : ℝ) := by
  let tail := a * r ^ 6 * (7 + r / (1 - r)) / (1 - r)
  have h := (contains_roundOut
    (a := ⟨tail, tail⟩) (x := (tail : ℝ)) ⟨le_rfl, le_rfl⟩).2
  have hUp : (a : ℝ) * (r : ℝ) ^ 6 * (7 + (r : ℝ) / (1 - (r : ℝ))) /
      (1 - (r : ℝ)) ≤ (error a r : ℝ) := by
    simpa only [error, tail, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_sub,
      Rat.cast_add, Rat.cast_ofNat, Rat.cast_one] using h
  refine le_trans ?_ hUp
  apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hr.le)
  rw [show 7 * (a : ℝ) * (r : ℝ) ^ 6 = ((a : ℝ) * (r : ℝ) ^ 6) * 7 by ring]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (div_nonneg hr₀
    (sub_nonneg.mpr hr.le))) (mul_nonneg ha (pow_nonneg hr₀ _))

def lowerBox (W : ComplexBox) (r : ℚ) : ComplexBox :=
  widen (hornerBox W lowerTerms) (error (lower 7) r)

def upperBox (W : ComplexBox) (r : ℚ) : ComplexBox :=
  widen (hornerBox W upperTerms) (error (upper 7) r)

private theorem lower_sum (w : ℂ) :
    horner w lowerTerms = (1 / 28 : ℂ) * ∑ n ∈ range 6,
      ((ordinaryHypergeometricCoefficient (9 / 8 : ℝ) (5 / 4) (15 / 8) n : ℝ) : ℂ) * w ^ n := by
  simp only [lowerTerms, lower, horner, sum_range_succ, sum_range_zero]
  norm_num [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
  ring

private theorem upper_sum (w : ℂ) :
    horner w upperTerms = (1 / 12 : ℂ) * ∑ n ∈ range 6,
      ((ordinaryHypergeometricCoefficient (5 / 4 : ℝ) (11 / 8) (17 / 8) n : ℝ) : ℂ) * w ^ n := by
  simp only [upperTerms, upper, horner, sum_range_succ, sum_range_zero]
  norm_num [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
  ring

private theorem shifted_tail {a b c p v R : ℝ} {w : ℂ} (hp : 0 ≤ p)
    (hTail : ‖euler a b c w - ∑ n ∈ range 6,
        ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ) * w ^ n‖ ≤ R)
    (hBound : p * R ≤ v) :
    ‖(p : ℂ) * euler a b c w - (p : ℂ) * ∑ n ∈ range 6,
      ((ordinaryHypergeometricCoefficient a b c n : ℝ) : ℂ) * w ^ n‖ ≤ v := by
  rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp]
  exact (mul_le_mul_of_nonneg_left hTail hp).trans hBound

theorem lower_derivative_contains {W : ComplexBox} {w : ℂ} {r : ℚ}
    (hw : W.Contains w) (hRadius : ‖w‖ ≤ (r : ℝ)) (hr : (r : ℝ) < 1) :
    ∃ d, HasDerivAt lowerEuler d w ∧ (lowerBox W r).Contains d := by
  have hRe := (Complex.re_le_norm w).trans_lt (hRadius.trans_lt hr)
  have hd := euler_hasDerivAt_shift (1 / 8) (1 / 4) (7 / 8) (by norm_num)
    (by norm_num) (by norm_num) w hRe
  have hd' : HasDerivAt lowerEuler ((1 / 28 : ℂ) * euler (9 / 8) (5 / 4) (15 / 8) w) w := by
    unfold lowerEuler
    convert hd using 2 <;> norm_num
  refine ⟨_, hd', widen_contains (horner_contains hw lowerTerms) ?_⟩
  rw [lower_sum]
  have hTail := remainder_le (a := (9 / 8 : ℝ)) (b := (5 / 4 : ℝ)) (c := (15 / 8 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 6 hRadius hr
  have hCoeff : (1 / 28 : ℝ) * ordinaryHypergeometricCoefficient (9 / 8 : ℝ) (5 / 4) (15 / 8) 6 =
      7 * (lower 7 : ℝ) := by
    norm_num [lower, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
  have hr₀ := (norm_nonneg w).trans hRadius
  have hBound := error_le (a := lower 7) (by norm_num [lower]) hr₀ hr
  have hBound' : (1 / 28 : ℝ) *
      (ordinaryHypergeometricCoefficient (9 / 8 : ℝ) (5 / 4) (15 / 8) 6 *
        (r : ℝ) ^ 6 / (1 - (r : ℝ))) ≤ (error (lower 7) r : ℝ) := by
    rw [← mul_div_assoc, ← mul_assoc, hCoeff]
    exact hBound
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    shifted_tail (p := (1 / 28 : ℝ)) (by norm_num) hTail hBound'

theorem upper_derivative_contains {W : ComplexBox} {w : ℂ} {r : ℚ}
    (hw : W.Contains w) (hRadius : ‖w‖ ≤ (r : ℝ)) (hr : (r : ℝ) < 1) :
    ∃ d, HasDerivAt upperEuler d w ∧ (upperBox W r).Contains d := by
  have hRe := (Complex.re_le_norm w).trans_lt (hRadius.trans_lt hr)
  have hd := euler_hasDerivAt_shift (1 / 4) (3 / 8) (9 / 8) (by norm_num)
    (by norm_num) (by norm_num) w hRe
  have hd' : HasDerivAt upperEuler ((1 / 12 : ℂ) * euler (5 / 4) (11 / 8) (17 / 8) w) w := by
    unfold upperEuler
    convert hd using 2 <;> norm_num
  refine ⟨_, hd', widen_contains (horner_contains hw upperTerms) ?_⟩
  rw [upper_sum]
  have hTail := remainder_le (a := (5 / 4 : ℝ)) (b := (11 / 8 : ℝ)) (c := (17 / 8 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 6 hRadius hr
  have hCoeff : (1 / 12 : ℝ) * ordinaryHypergeometricCoefficient (5 / 4 : ℝ) (11 / 8) (17 / 8) 6 =
      7 * (upper 7 : ℝ) := by
    norm_num [upper, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
  have hr₀ := (norm_nonneg w).trans hRadius
  have hBound := error_le (a := upper 7) (by norm_num [upper]) hr₀ hr
  have hBound' : (1 / 12 : ℝ) *
      (ordinaryHypergeometricCoefficient (5 / 4 : ℝ) (11 / 8) (17 / 8) 6 *
        (r : ℝ) ^ 6 / (1 - (r : ℝ))) ≤ (error (upper 7) r : ℝ) := by
    rw [← mul_div_assoc, ← mul_assoc, hCoeff]
    exact hBound
  simpa only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat] using
    shifted_tail (p := (1 / 12 : ℝ)) (by norm_num) hTail hBound'

end Bolza.KYBall.KYNativeZEllipseDerivativeBox

#print axioms Bolza.KYBall.KYNativeZEllipseDerivativeBox.lower_derivative_contains
#print axioms Bolza.KYBall.KYNativeZEllipseDerivativeBox.upper_derivative_contains
