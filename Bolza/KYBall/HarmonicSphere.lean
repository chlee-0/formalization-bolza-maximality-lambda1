/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HarmonicCoordinates

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.HarmonicSphere

open Complex
open scoped ComplexConjugate
open HarmonicCoordinates hiding round

private theorem roundDenom_ne (z : ℂ) : 1 + normSq z ≠ 0 :=
  ne_of_gt (by linarith [BranchTrial.normSq_nonneg z])

/-- The round normal is orthogonal to the numerator of the KY quadratic column. -/
theorem round_dot_numerator (z : ℂ) :
    (∑ j : Fin 3, (HarmonicCoordinates.round z j : ℂ) * numerator j z) = 0 := by
  have hd := roundDenom_ne z
  simp only [normSq_apply] at hd
  apply Complex.ext <;>
    simp only [Fin.sum_univ_three, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im] <;>
    norm_num [Fin.sum_univ_three, HarmonicCoordinates.round, numerator, BranchTrial.sphereX,
      BranchTrial.sphereY, BranchTrial.sphereZ, normSq_apply, pow_two,
      Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im] <;>
    field_simp [hd] <;> ring

/-- The KY quadratic column is isotropic before inserting its common denominator. -/
theorem numerator_square_sum (z : ℂ) : (∑ j : Fin 3, numerator j z ^ 2) = 0 := by
  simp [Fin.sum_univ_three, numerator, mul_pow, Complex.I_sq] <;> ring

/-- The first harmonic identity of KY, in the finite sphere coordinate. -/
theorem round_dot_v (z : ℂ) : (∑ j : Fin 3, (HarmonicCoordinates.round z j : ℂ) * v j z) = 0 := by
  simp only [v, ← mul_div_assoc, ← Finset.sum_div, round_dot_numerator, zero_div]

/-- The second harmonic identity of KY, in the finite sphere coordinate. -/
theorem v_square_sum (z : ℂ) : (∑ j : Fin 3, v j z ^ 2) = 0 := by
  simp only [v, div_pow, ← Finset.sum_div, numerator_square_sum, zero_div]

private theorem numeratorNormSum (z : ℂ) :
    (∑ l : Fin 3, ‖numerator l z‖ ^ 2) = 2 * (1 + normSq z) ^ 2 := by
  simp only [← Complex.normSq_eq_norm_sq]
  norm_num [Fin.sum_univ_three, numerator,
    normSq_apply, pow_two, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im] <;> ring

private theorem numeratorGram (z : ℂ) (i j : Fin 3) :
    2 * (conj (numerator i z) * numerator j z).re =
      2 * (1 + normSq z) ^ 2 * (delta i j - HarmonicCoordinates.round z i * HarmonicCoordinates.round z j) := by
  have hd := roundDenom_ne z
  simp only [normSq_apply] at hd
  fin_cases i <;> fin_cases j <;>
    norm_num [delta, HarmonicCoordinates.round, numerator, BranchTrial.sphereX, BranchTrial.sphereY,
      BranchTrial.sphereZ, normSq_apply, pow_two, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im] <;>
    field_simp [hd] <;> ring

private theorem sign_abs (side : Bool) (i : Fin 3) : |chartSign side i| = 1 := by
  cases side <;> fin_cases i <;> norm_num [chartSign]

private theorem sign_delta (side : Bool) (i j : Fin 3) :
    (chartSign side i * chartSign side j) * delta i j = delta i j := by
  by_cases h : i = j
  · subst j
    cases side <;> fin_cases i <;> norm_num [chartSign, delta]
  · simp [delta, h]

private theorem scale_pair (c u w : ℂ) (s t : ℝ) :
    2 * ((c * (s : ℂ) * conj u) * conj (c * (t : ℂ) * conj w)).re =
      ‖c‖ ^ 2 * (s * t) * (2 * (conj u * w).re) := by
  simp only [← Complex.normSq_eq_norm_sq, normSq_apply, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, zero_add] <;> ring

/-- KY's pointwise Gram identity for the stereographic numerator with a common
complex scale. The reciprocal chart makes the same sign changes in both columns. -/
theorem scaledGram (side : Bool) (z c : ℂ) (i j : Fin 3) :
    2 * ((c * (chartSign side i : ℂ) * conj (numerator i z)) *
      conj (c * (chartSign side j : ℂ) * conj (numerator j z))).re =
      (∑ l : Fin 3, ‖c * (chartSign side l : ℂ) * conj (numerator l z)‖ ^ 2) *
        (delta i j - (chartSign side i * HarmonicCoordinates.round z i) * (chartSign side j * HarmonicCoordinates.round z j)) := by
  have hsign : (chartSign side i * chartSign side j) *
      (delta i j - HarmonicCoordinates.round z i * HarmonicCoordinates.round z j) =
      delta i j - (chartSign side i * HarmonicCoordinates.round z i) * (chartSign side j * HarmonicCoordinates.round z j) := by
    rw [mul_sub, sign_delta]
    ring
  rw [scale_pair, numeratorGram, ← numeratorNormSum]
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, sign_abs,
    mul_one, Complex.norm_conj, mul_pow, ← Finset.mul_sum]
  rw [← hsign]
  ring

end Bolza.KYBall.HarmonicSphere
