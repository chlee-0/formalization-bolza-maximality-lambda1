/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualAngularMoments

/-! Exact rational-pair evaluation of the invariant monomial moments on the KY wedge.

The normalizing factor is the slope `chi`. The wedge area is `chi / 2`,
so the value of `M` is half the Euclidean average in the KY manuscript.
-/

namespace Bolza.KYBall.KleinResidualQuadraticMoments

set_option autoImplicit false

open MeasureTheory
open KleinOctagonSquare (chi)
open KleinResidualAngularMoments (angularCoeff moment_eq_binomial)
open KleinResidualInvariantJets (radial angular)
open KleinResidualWedgeMoments (wedge)
open scoped BigOperators

/-- The two rational coefficients of `a + b * √2`. -/
structure Pair where
  a : ℚ
  b : ℚ

noncomputable def eval (x : Pair) : ℝ := (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2

def add (x y : Pair) : Pair := ⟨x.a + y.a, x.b + y.b⟩

def mul (x y : Pair) : Pair := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩

def scale (c : ℚ) (x : Pair) : Pair := ⟨c * x.a, c * x.b⟩

def pow (x : Pair) : ℕ → Pair
  | 0 => ⟨1, 0⟩
  | n + 1 => mul (pow x n) x

private theorem sqrt_two_sq : (Real.sqrt 2) ^ 2 = (2 : ℝ) :=
  Real.sq_sqrt (by norm_num)

theorem eval_add (x y : Pair) : eval (add x y) = eval x + eval y := by
  simp only [add, eval, Rat.cast_add]
  ring

theorem eval_mul (x y : Pair) : eval (mul x y) = eval x * eval y := by
  simp only [mul, eval, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  linear_combination -((x.b : ℝ) * (y.b : ℝ)) * sqrt_two_sq

theorem eval_scale (c : ℚ) (x : Pair) : eval (scale c x) = (c : ℝ) * eval x := by
  simp only [scale, eval, Rat.cast_mul]
  ring

theorem eval_pow (x : Pair) (n : ℕ) : eval (pow x n) = eval x ^ n := by
  induction n with
  | zero => simp [pow, eval]
  | succ n ih => rw [pow, eval_mul, ih, pow_succ]

/-- Strict positivity using rational signs and a square comparison for opposite signs. -/
def positive (x : Pair) : Bool :=
  if 0 ≤ x.a then
    if 0 ≤ x.b then decide (0 < x.a ∨ 0 < x.b)
    else decide (2 * x.b ^ 2 < x.a ^ 2)
  else
    if 0 ≤ x.b then decide (x.a ^ 2 < 2 * x.b ^ 2)
    else false

private theorem sqrt_mul_sq (b : ℝ) : (b * Real.sqrt 2) ^ 2 = 2 * b ^ 2 := by
  rw [mul_pow, sqrt_two_sq, mul_comm]

theorem positive_iff (x : Pair) : positive x = true ↔ 0 < eval x := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  by_cases ha : 0 ≤ x.a <;> by_cases hb : 0 ≤ x.b
  · have ha' : 0 ≤ (x.a : ℝ) := Rat.cast_nonneg.mpr ha
    have hb' : 0 ≤ (x.b : ℝ) := Rat.cast_nonneg.mpr hb
    simp only [positive, if_pos ha, if_pos hb, decide_eq_true_eq, eval]
    constructor
    · rintro (h | h)
      · exact add_pos_of_pos_of_nonneg (Rat.cast_pos.mpr h) (mul_nonneg hb' hs.le)
      · exact add_pos_of_nonneg_of_pos ha' (mul_pos (Rat.cast_pos.mpr h) hs)
    · intro h
      by_contra! hn
      have h₁ : (x.a : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hn.1
      have h₂ : (x.b : ℝ) ≤ 0 := Rat.cast_nonpos.mpr hn.2
      exact (not_lt_of_ge (add_nonpos h₁ (mul_nonpos_of_nonpos_of_nonneg h₂ hs.le))) h
  · have ha' : 0 ≤ (x.a : ℝ) := Rat.cast_nonneg.mpr ha
    have hb' : (x.b : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (le_of_not_ge hb)
    have hn : 0 ≤ -((x.b : ℝ) * Real.sqrt 2) :=
      neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg hb' hs.le)
    have hsq : (-((x.b : ℝ) * Real.sqrt 2)) ^ 2 = 2 * (x.b : ℝ) ^ 2 := by
      rw [neg_sq, sqrt_mul_sq]
    have hc : (2 : ℚ) * x.b ^ 2 < x.a ^ 2 ↔
        (2 : ℝ) * (x.b : ℝ) ^ 2 < (x.a : ℝ) ^ 2 := by
      constructor <;> intro h <;> exact_mod_cast h
    simp only [positive, if_pos ha, if_neg hb, decide_eq_true_eq, eval]
    rw [hc, ← hsq, sq_lt_sq₀ hn ha']
    constructor <;> intro h <;> linarith only [h]
  · have ha' : (x.a : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (le_of_not_ge ha)
    have hb' : 0 ≤ (x.b : ℝ) := Rat.cast_nonneg.mpr hb
    have hn : 0 ≤ -(x.a : ℝ) := neg_nonneg.mpr ha'
    have hm : 0 ≤ (x.b : ℝ) * Real.sqrt 2 := mul_nonneg hb' hs.le
    have hsq : (-(x.a : ℝ)) ^ 2 = (x.a : ℝ) ^ 2 := by rw [neg_sq]
    have hc : x.a ^ 2 < (2 : ℚ) * x.b ^ 2 ↔
        (x.a : ℝ) ^ 2 < (2 : ℝ) * (x.b : ℝ) ^ 2 := by
      constructor <;> intro h <;> exact_mod_cast h
    simp only [positive, if_neg ha, if_pos hb, decide_eq_true_eq, eval]
    rw [hc, ← hsq, ← sqrt_mul_sq, sq_lt_sq₀ hn hm]
    constructor <;> intro h <;> linarith only [h]
  · have ha' : (x.a : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (le_of_not_ge ha)
    have hb' : (x.b : ℝ) ≤ 0 := Rat.cast_nonpos.mpr (le_of_not_ge hb)
    have h : (x.a : ℝ) + (x.b : ℝ) * Real.sqrt 2 ≤ 0 :=
      add_nonpos ha' (mul_nonpos_of_nonpos_of_nonneg hb' hs.le)
    simp [positive, ha, hb, eval, not_lt_of_ge h]

/-- Compare two pairs by testing the sign of their difference. -/
def lt (x y : Pair) : Bool := positive (add y (scale (-1) x))

theorem lt_iff (x y : Pair) : lt x y = true ↔ eval x < eval y := by
  rw [lt, positive_iff, eval_add, eval_scale]
  simp only [Rat.cast_neg, Rat.cast_one, neg_one_mul, ← sub_eq_add_neg, sub_pos]

private def sumRange (f : ℕ → Pair) : ℕ → Pair
  | 0 => ⟨0, 0⟩
  | n + 1 => add (sumRange f n) (f n)

private theorem eval_sumRange (f : ℕ → Pair) (n : ℕ) :
    eval (sumRange f n) = ∑ a ∈ Finset.range n, eval (f a) := by
  induction n with
  | zero => simp [sumRange, eval]
  | succ n ih => rw [sumRange, eval_add, ih, Finset.sum_range_succ]

/-- The squared slope of the actual normalized wedge. -/
def chiSq : Pair := ⟨3, -2⟩

theorem eval_chiSq : eval chiSq = chi ^ 2 := by
  norm_num [eval, chiSq, chi] <;> nlinarith only [sqrt_two_sq]

private def term (i j a b : ℕ) : Pair :=
  scale ((i.choose a : ℚ) * ((2 * j).choose b : ℚ) * (-1 : ℚ) ^ b /
    ((2 : ℚ) * ((a : ℚ) + j + b) + 1)) (pow chiSq (a + j + b))

private theorem eval_term (i j a b : ℕ) :
    eval (term i j a b) = angularCoeff i j a b * (chi ^ 2) ^ (a + j + b) /
      ((2 : ℝ) * ((a : ℝ) + j + b) + 1) := by
  rw [term, eval_scale, eval_pow, eval_chiSq]
  unfold angularCoeff
  push_cast <;> ring

/-- The invariant monomial moment with the common factor `chi` removed. -/
def M (i j : ℕ) : Pair :=
  scale (((2 : ℚ) * i + 8 * j + 2)⁻¹)
    (sumRange (fun a => sumRange (term i j a) (2 * j + 1)) (i + 1))

theorem eval_M (i j : ℕ) : eval (M i j) = ((2 : ℝ) * i + 8 * j + 2)⁻¹ *
    ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (2 * j + 1),
      angularCoeff i j a b * (chi ^ 2) ^ (a + j + b) /
        ((2 : ℝ) * ((a : ℝ) + j + b) + 1) := by
  simp only [M, eval_scale, eval_sumRange, eval_term, Rat.cast_inv, Rat.cast_add,
    Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]

private theorem chi_pos : 0 < chi := by
  unfold chi
  exact sub_pos.mpr ((Real.lt_sqrt (by norm_num)).mpr (by norm_num))

/-- The Lebesgue integral on the actual side-normal wedge equals the exact pair
evaluation times the common factor `chi`. -/
theorem integral_eq_chi_mul_eval (i j : ℕ) :
    (∫ p in wedge chi, radial p ^ i * angular p ^ j) = chi * eval (M i j) := by
  rw [moment_eq_binomial chi_pos, eval_M, div_eq_mul_inv, mul_assoc]

/-- The rational sign test compares two individual invariant monomial integrals. -/
theorem moment_lt_iff (i j k l : ℕ) : lt (M i j) (M k l) = true ↔
    (∫ p in wedge chi, radial p ^ i * angular p ^ j) <
      ∫ p in wedge chi, radial p ^ k * angular p ^ l := by
  rw [lt_iff, integral_eq_chi_mul_eval, integral_eq_chi_mul_eval, mul_lt_mul_iff_right₀ chi_pos]

end Bolza.KYBall.KleinResidualQuadraticMoments
#print axioms Bolza.KYBall.KleinResidualQuadraticMoments.eval_add
#print axioms Bolza.KYBall.KleinResidualQuadraticMoments.eval_mul
#print axioms Bolza.KYBall.KleinResidualQuadraticMoments.eval_scale
#print axioms Bolza.KYBall.KleinResidualQuadraticMoments.eval_pow
#print axioms Bolza.KYBall.KleinResidualQuadraticMoments.positive_iff
#print axioms Bolza.KYBall.KleinResidualQuadraticMoments.lt_iff
#print axioms Bolza.KYBall.KleinResidualQuadraticMoments.eval_chiSq
#print axioms Bolza.KYBall.KleinResidualQuadraticMoments.eval_M
#print axioms Bolza.KYBall.KleinResidualQuadraticMoments.integral_eq_chi_mul_eval
#print axioms Bolza.KYBall.KleinResidualQuadraticMoments.moment_lt_iff
