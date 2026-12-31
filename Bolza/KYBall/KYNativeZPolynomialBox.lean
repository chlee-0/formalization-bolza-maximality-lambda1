/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.OctagonResidualTrial
import Bolza.S33PsiRoundedComplex
import Mathlib.Algebra.BigOperators.Field

/-! Nested Horner evaluation of the literal trial polynomial. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZPolynomialBox

open Finset
open OctagonResidualTrial (coefficients polynomial sideFactor)
open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (point mul square)

private def horner : ℕ → (ℕ → ℝ) → ℝ → ℝ
  | 0, _, _ => 0
  | n + 1, a, s => (horner n (fun k => a (k + 1)) s) * s + a 0

private def hornerBox : ℕ → (ℕ → Interval) → Interval → Interval
  | 0, _, _ => point 0
  | n + 1, a, s => (mul (hornerBox n (fun k => a (k + 1)) s) s).add (a 0)

private theorem horner_eq_sum (n : ℕ) (a : ℕ → ℝ) (s : ℝ) :
    horner n a s = ∑ k ∈ range n, a k * s ^ k := by
  induction n generalizing a with
  | zero => simp [horner]
  | succ n ih =>
    rw [horner, ih, sum_range_succ']
    simp only [pow_zero, mul_one, sum_mul, pow_succ, ← mul_assoc]

private theorem horner_contains (n : ℕ) {a : ℕ → ℝ} {A : ℕ → Interval} {s : ℝ}
    {S : Interval} (ha : ∀ k, (A k).Contains (a k)) (hs : S.Contains s) :
    (hornerBox n A S).Contains (horner n a s) := by
  induction n generalizing a A with
  | zero =>
    simpa only [hornerBox, horner, Rat.cast_zero] using S33PsiRoundedComplex.contains_point 0
  | succ n ih =>
    exact Interval.contains_add
      (S33PsiRoundedComplex.contains_mul (ih (fun k => ha (k + 1))) hs) (ha 0)

private def coefficient (j i : ℕ) : ℚ :=
  (((((coefficients[j]?).getD #[])[i]?).getD 0 : ℤ) : ℚ) / 4000000000

private def row (j : ℕ) (s : ℝ) : ℝ :=
  horner (27 - 4 * j) (fun i => (coefficient j i : ℝ)) s

private def rowBox (j : ℕ) (S : Interval) : Interval :=
  hornerBox (27 - 4 * j) (fun i => point (coefficient j i)) S

private theorem row_contains (j : ℕ) {s : ℝ} {S : Interval} (hs : S.Contains s) :
    (rowBox j S).Contains (row j s) :=
  horner_contains _ (fun i => S33PsiRoundedComplex.contains_point (coefficient j i)) hs

private theorem row_eq (j : ℕ) (s : ℝ) :
    row j s = (∑ i ∈ range (27 - 4 * j),
      (((((coefficients[j]?).getD #[])[i]?).getD 0 : ℤ) : ℝ) * s ^ i) / 4000000000 := by
  unfold row
  rw [horner_eq_sum, Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  simp only [coefficient, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  ring

def polynomialBox (S W : Interval) : Interval :=
  let inner := hornerBox 7 (fun j => rowBox j (S.add (point (3 / 5)).neg)) W
  let side := (mul ((point 1).add S.neg) (square ((point 2).add S.neg))).add W
  mul side inner

theorem polynomial_contains {S W : Interval} {s w : ℝ}
    (hs : S.Contains s) (hw : W.Contains w) :
    (polynomialBox S W).Contains (polynomial s w) := by
  have hpoint (x : ℚ) := S33PsiRoundedComplex.contains_point x
  have hShift : (S.add (point (3 / 5)).neg).Contains (s - 3 / 5) := by
    simpa only [sub_eq_add_neg, Rat.cast_div, Rat.cast_ofNat] using
      Interval.contains_add hs (Interval.contains_neg (hpoint (3 / 5)))
  have hSide : ((mul ((point 1).add S.neg) (square ((point 2).add S.neg))).add W).Contains
      (sideFactor s w) := by
    simpa only [sideFactor, sub_eq_add_neg, Rat.cast_one, Rat.cast_ofNat] using
      Interval.contains_add (S33PsiRoundedComplex.contains_mul
        (Interval.contains_add (hpoint 1) (Interval.contains_neg hs))
        (S33PsiRoundedComplex.contains_square
          (Interval.contains_add (hpoint 2) (Interval.contains_neg hs)))) hw
  have h := S33PsiRoundedComplex.contains_mul hSide
    (horner_contains 7 (fun j => row_contains j hShift) hw)
  have he : sideFactor s w * horner 7 (fun j => row j (s - 3 / 5)) w = polynomial s w := by
    rw [horner_eq_sum, polynomial]
    simp_rw [row_eq, div_mul_eq_mul_div, ← Finset.sum_div]
    simp only [Finset.sum_mul]
    ring
  rw [he] at h
  exact h

end Bolza.KYBall.KYNativeZPolynomialBox

#print axioms Bolza.KYBall.KYNativeZPolynomialBox.polynomial_contains
