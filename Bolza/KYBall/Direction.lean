/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! The pointwise projection identity in KY. -/

@[expose] public section

namespace Bolza.KYBall.Direction

open scoped BigOperators ComplexConjugate

private theorem eq_zero_of_sum_mul_self (a : Fin 3 → ℝ)
    (h : ∑ i, a i * a i = 0) (i : Fin 3) : a i = 0 := by
  have hi := Finset.single_le_sum (f := fun j : Fin 3 => a j * a j)
    (fun j _ => mul_self_nonneg (a j)) (Finset.mem_univ i)
  rw [h] at hi
  exact (mul_eq_zero.mp (le_antisymm hi (mul_self_nonneg _))).elim id id

/-- The two orthogonal tangential rows give the projection onto the plane normal to `n`. -/
private theorem tangential_projection (a b n : Fin 3 → ℝ) (q : ℝ)
    (ha : ∑ k, a k * a k = q) (hb : ∑ k, b k * b k = q)
    (hab : ∑ k, a k * b k = 0) (han : ∑ k, a k * n k = 0)
    (hbn : ∑ k, b k * n k = 0) (hn : ∑ k, n k * n k = 1) (i j : Fin 3) :
    a i * a j + b i * b j = q * ((if i = j then 1 else 0) - n i * n j) := by
  by_cases hq : q = 0
  · simp [hq, eq_zero_of_sum_mul_self a (ha.trans hq),
      eq_zero_of_sum_mul_self b (hb.trans hq)]
  let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![a, b, n]
  let B : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of ![fun k => a k / q, fun k => b k / q, n]
  have hba : ∑ k, b k * a k = 0 := by simpa only [mul_comm] using hab
  have hna : ∑ k, n k * a k = 0 := by simpa only [mul_comm] using han
  have hnb : ∑ k, n k * b k = 0 := by simpa only [mul_comm] using hbn
  have sum_div (f : Fin 3 → ℝ) : (∑ k, f k / q) = (∑ k, f k) / q := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  have hAB : A * B.transpose = 1 := by
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [A, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Fin.ext_iff, ← mul_div_assoc, sum_div,
        ha, hb, hab, hba, han, hna, hbn, hnb, hn, hq]
  have hBA : B.transpose * A = 1 := mul_eq_one_comm.mp hAB
  have hij := congrFun (congrFun hBA i) j
  simp only [A, B, Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
    Matrix.of_apply, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, div_mul_eq_mul_div₀, ← add_div] at hij
  have hd := (div_eq_iff hq).mp (eq_sub_of_add_eq hij)
  exact hd.trans (mul_comm _ _)

/-- The pointwise direction identity of KY for an isotropic complex column orthogonal to a real
unit column. The squared lengths of its real and imaginary parts are both half its squared norm. -/
theorem pointwise_entry (v : Fin 3 → ℂ) (n : Fin 3 → ℝ)
    (hv : ∑ k, v k ^ 2 = 0) (hvn : ∑ k, (n k : ℂ) * v k = 0)
    (hn : ∑ k, n k ^ 2 = 1) (i j : Fin 3) :
    2 * (v i * conj (v j)).re =
      (∑ k, ‖v k‖ ^ 2) * ((if i = j then 1 else 0) - n i * n j) := by
  let q : ℝ := (∑ k, ‖v k‖ ^ 2) / 2
  have hre := congrArg Complex.re hv
  simp only [Fin.sum_univ_three, pow_two, Complex.add_re, Complex.mul_re,
    Complex.zero_re] at hre
  have him := congrArg Complex.im hv
  simp only [Fin.sum_univ_three, pow_two, Complex.add_im, Complex.mul_im,
    Complex.zero_im] at him
  have ha : ∑ k, (v k).re * (v k).re = q := by
    simp only [q, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Fin.sum_univ_three]
    linear_combination (1 / 2 : ℝ) * hre
  have hb : ∑ k, (v k).im * (v k).im = q := by
    simp only [q, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Fin.sum_univ_three]
    linear_combination (-1 / 2 : ℝ) * hre
  have hab : ∑ k, (v k).re * (v k).im = 0 := by
    simp only [Fin.sum_univ_three]
    linear_combination (1 / 2 : ℝ) * him
  have han : ∑ k, (v k).re * n k = 0 := by
    simpa only [Fin.sum_univ_three, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_re, zero_mul, sub_zero, mul_comm] using
      congrArg Complex.re hvn
  have hbn : ∑ k, (v k).im * n k = 0 := by
    simpa only [Fin.sum_univ_three, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.zero_im, zero_mul, zero_add, add_zero, mul_comm] using
      congrArg Complex.im hvn
  have hp := tangential_projection (fun k => (v k).re) (fun k => (v k).im) n q
    ha hb hab han hbn (by simpa only [pow_two] using hn) i j
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  dsimp only [q] at hp
  linear_combination 2 * hp

private theorem norm_sq_combination (v : Fin 3 → ℂ) (n ξ : Fin 3 → ℝ)
    (hv : ∑ k, v k ^ 2 = 0) (hvn : ∑ k, (n k : ℂ) * v k = 0)
    (hn : ∑ k, n k ^ 2 = 1) :
    ‖∑ k, (ξ k : ℂ) * v k‖ ^ 2 =
      ((∑ k, ‖v k‖ ^ 2) / 2) * ((∑ k, ξ k ^ 2) - (∑ k, ξ k * n k) ^ 2) := by
  let S : ℝ := ∑ k, ‖v k‖ ^ 2
  change _ = (S / 2) * ((∑ k, ξ k ^ 2) - (∑ k, ξ k * n k) ^ 2)
  have h (i j : Fin 3) : 2 * ((v i).re * (v j).re - (v i).im * (-(v j).im)) =
      S * ((if i = j then 1 else 0) - n i * n j) := by
    simpa only [Complex.mul_re, Complex.conj_re, Complex.conj_im] using
      pointwise_entry v n hv hvn hn i j
  have h00 := h 0 0
  have h11 := h 1 1
  have h22 := h 2 2
  have h01 := h 0 1
  have h02 := h 0 2
  have h12 := h 1 2
  norm_num [Fin.ext_iff] at h00 h11 h22 h01 h02 h12
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Fin.sum_univ_three,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, zero_add, add_zero]
  linear_combination (ξ 0 ^ 2 / 2) * h00 + (ξ 1 ^ 2 / 2) * h11 + (ξ 2 ^ 2 / 2) * h22 +
    (ξ 0 * ξ 1) * h01 + (ξ 0 * ξ 2) * h02 + (ξ 1 * ξ 2) * h12

/-- The pointwise directional bound of KY. -/
theorem direction_bound (v : Fin 3 → ℂ) (n ξ : Fin 3 → ℝ)
    (hv : ∑ k, v k ^ 2 = 0) (hvn : ∑ k, (n k : ℂ) * v k = 0)
    (hn : ∑ k, n k ^ 2 = 1) :
    ‖∑ k, (ξ k : ℂ) * v k‖ ^ 2 ≤ (∑ k, ‖v k‖ ^ 2) * (∑ k, ξ k ^ 2) / 2 := by
  rw [norm_sq_combination v n ξ hv hvn hn]
  have hS : 0 ≤ (∑ k, ‖v k‖ ^ 2) / 2 :=
    div_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg ‖v k‖) (by norm_num)
  calc
    _ ≤ ((∑ k, ‖v k‖ ^ 2) / 2) * (∑ k, ξ k ^ 2) :=
      mul_le_mul_of_nonneg_left (sub_le_self _ (sq_nonneg _)) hS
    _ = _ := by ring

end Bolza.KYBall.Direction
