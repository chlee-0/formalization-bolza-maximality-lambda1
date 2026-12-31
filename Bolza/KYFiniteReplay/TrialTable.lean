/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialCentering

/-! Pointwise coefficient choices in the stored KY trial tables.
The constant terms absorb the difference at the current length. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialTable

open Analytic
open Basic (Interval)
open PaperSkeleton.Theta (Triple)

private def tailValue (a : Fin 10 → ℝ) (x : Triple) : ℝ :=
  ∑ k : Fin 9, a k.succ * monomial x k.succ

private theorem eval_eq_constant_add_tail (a : Fin 10 → ℝ) (x : Triple) :
    eval a x = a 0 + tailValue a x := by
  unfold eval tailValue
  rw [Fin.sum_univ_succ]
  change a 0 * 1 + _ = _
  rw [mul_one]

private def rowAt (a : Fin 10 → ℝ) (x : Triple) (v : ℝ) : Fin 10 → ℝ :=
  Function.update a 0 (v - tailValue a x)

private theorem eval_rowAt (a : Fin 10 → ℝ) (x : Triple) (v : ℝ) :
    eval (rowAt a x v) x = v := by
  rw [eval_eq_constant_add_tail]
  have hTail : tailValue (rowAt a x v) x = tailValue a x := by
    unfold tailValue
    apply Finset.sum_congr rfl
    intro k _
    rw [rowAt, Function.update_of_ne (Fin.succ_ne_zero k)]
  simp only [rowAt, Function.update_self]
  change v - tailValue a x + tailValue (rowAt a x v) x = v
  rw [hTail, sub_add_cancel]

private theorem rowAt_enclosed (I : Fin 10 → Interval) (a : Fin 10 → ℝ)
    (x : Triple) (v : ℝ) (hOther : ∀ k ≠ 0, (I k).contains (a k))
    (hConst : (I 0).contains (a 0 + (v - eval a x))) :
    ∀ k, (I k).contains (rowAt a x v k) := by
  intro k
  by_cases hk : k = 0
  · subst k
    simp only [rowAt, Function.update_self]
    rw [eval_eq_constant_add_tail] at hConst
    convert hConst using 1 <;> ring
  · rw [rowAt, Function.update_of_ne hk]
    exact hOther k hk

/-- Enclosed row values at one length give a single choice of
coefficients for every trial column at that length. -/
theorem coefficients_at (B : Block) (x : Triple) (a : Coefficients)
    (P : MatrixEntry → ℝ) (H : Fin 5 → ℝ)
    (hp : ∀ e k, k ≠ 0 → (B.P e k).contains (a.P e k))
    (hh : ∀ i k, k ≠ 0 → (B.H i k).contains (a.H i k))
    (hq : ∀ k, (B.q k).contains (a.q k))
    (hp0 : ∀ e, (B.P e 0).contains (a.P e 0 + (P e - eval (a.P e) x)))
    (hh0 : ∀ i, (B.H i 0).contains (a.H i 0 + (H i - eval (a.H i) x))) :
    ∃ c : Coefficients, c.enclosed B ∧ c.q = a.q ∧
      (∀ e, eval (c.P e) x = P e) ∧ (∀ i, eval (c.H i) x = H i) := by
  let c : Coefficients := {
    P := fun e => rowAt (a.P e) x (P e)
    H := fun i => rowAt (a.H i) x (H i)
    q := a.q }
  refine ⟨c, ⟨?_, ?_, hq⟩, rfl, ?_, ?_⟩
  · intro e
    exact rowAt_enclosed (B.P e) (a.P e) x (P e) (hp e) (hp0 e)
  · intro i
    exact rowAt_enclosed (B.H i) (a.H i) x (H i) (hh i) (hh0 i)
  · intro e
    exact eval_rowAt (a.P e) x (P e)
  · intro i
    exact eval_rowAt (a.H i) x (H i)

/-- A quadratic-form bound at a length and a uniform mass remainder
give the same centered estimate with the stored choices. -/
theorem centered_le_of_table (Λ A Umodel U energy mass mean Pmodel P H : ℝ)
    (hΛ : 0 ≤ Λ) (hA : 0 < A) (hU : Umodel ≤ U) (hBelow : 2 * U < A)
    (hP : Pmodel ≤ P)
    (hShift : ∀ t : ℝ, energy - Λ * mass + 2 * Λ * t * mean - Λ * A * t ^ 2 ≤
      Pmodel + 2 * Λ * t * H - Λ * (A - 2 * Umodel) * t ^ 2) :
    energy - Λ * mass + Λ * mean ^ 2 / A ≤ P + Λ * H ^ 2 / (A - 2 * U) := by
  apply TrialCentering.centered_le_of_shifts Λ A U energy mass mean P H hΛ hA hBelow
  intro t
  apply (hShift t).trans
  have hDiff : 0 ≤ (Λ * t ^ 2) * (2 * (U - Umodel)) :=
    mul_nonneg (mul_nonneg hΛ (sq_nonneg t))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hU))
  nlinarith only [hP, hDiff]


/-- Transfer an all-shifts product-rule bound to the exact integral.
The rule mass of the constant function cancels. The signed errors
are required only for the uncentered quadratic and the mean. -/
theorem centered_le_of_rule (Λ A ruleArea Umodel U energy mass mean
    ruleQuadratic ruleMean modelQuadratic modelMean quadraticError meanError P H : ℝ)
    (hΛ : 0 ≤ Λ) (hA : 0 < A) (hU : Umodel ≤ U) (hBelow : 2 * U < A)
    (hQuadraticError : energy - Λ * mass = ruleQuadratic + quadraticError)
    (hMeanError : mean = ruleMean + meanError)
    (hP : modelQuadratic + quadraticError ≤ P) (hH : H = modelMean + meanError)
    (hRule : ∀ t : ℝ, ruleQuadratic + 2 * Λ * t * ruleMean - Λ * ruleArea * t ^ 2 ≤
      modelQuadratic + 2 * Λ * t * modelMean - Λ * (ruleArea - 2 * Umodel) * t ^ 2) :
    energy - Λ * mass + Λ * mean ^ 2 / A ≤ P + Λ * H ^ 2 / (A - 2 * U) := by
  apply centered_le_of_table Λ A Umodel U energy mass mean (modelQuadratic + quadraticError) P H
    hΛ hA hU hBelow hP
  intro t
  rw [hQuadraticError, hMeanError, hH]
  linarith only [hRule t]

end Bolza.KYFiniteReplay.TrialTable

#print axioms Bolza.KYFiniteReplay.TrialTable.coefficients_at
#print axioms Bolza.KYFiniteReplay.TrialTable.centered_le_of_table
#print axioms Bolza.KYFiniteReplay.TrialTable.centered_le_of_rule
