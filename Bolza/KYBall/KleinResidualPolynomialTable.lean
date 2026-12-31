/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualInvariantMonomials
import Bolza.KYBall.KleinResidualInvariantLoad
import Mathlib.Data.Nat.Choose.Sum

/-!
Integer expansion of the KY trial and its two shifted-load terms.
The trial is the octagon polynomial of KY. The two load coefficients
and integer scaling follow the residual calculation.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.KleinResidualPolynomialTable

open scoped BigOperators ContDiff
open ThinPartFermi (Plane)
open KleinTrialMonomial (monomial derivative)
open KleinResidualInvariantOperators (partialS partialW invariantEuler invariantLaplacian)
open KleinResidualInvariantMonomials (invariantEuler_monomial invariantLaplacian_monomial)
open KleinResidualInvariantLoad (trialPolynomial trialPolynomial_smooth residualA residualB)

/-- The indices are the exponent of s, the exponent of omega, and the integer coefficient. -/
abbrev Term := ℕ × ℕ × ℤ

/-- Evaluate a finite integer coefficient table in the two invariant variables. -/
noncomputable def eval : List Term → Plane → ℝ
  | [], _ => 0
  | (i, j, c) :: P, p => (c : ℝ) * monomial i j p + eval P p

theorem eval_append (P R : List Term) (p : Plane) :
    eval (P ++ R) p = eval P p + eval R p := by
  induction P with
  | nil => simp [eval]
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    simp only [List.cons_append, eval, ih, add_assoc]

private def mulTerm (i j : ℕ) (c : ℤ) (P : List Term) : List Term :=
  P.map fun (k, l, d) => (i + k, j + l, c * d)

private theorem eval_mulTerm (i j : ℕ) (c : ℤ) (P : List Term) (p : Plane) :
    eval (mulTerm i j c P) p = (c : ℝ) * monomial i j p * eval P p := by
  induction P with
  | nil => simp [mulTerm, eval]
  | cons t P ih =>
    rcases t with ⟨k, l, d⟩
    change (↑(c * d) : ℝ) * monomial (i + k) (j + l) p +
      eval (mulTerm i j c P) p = _
    rw [ih]
    simp only [eval, Int.cast_mul, monomial, pow_add]
    ring

private def mul (P R : List Term) : List Term :=
  P.flatMap fun (i, j, c) => mulTerm i j c R

private theorem eval_mul (P R : List Term) (p : Plane) :
    eval (mul P R) p = eval P p * eval R p := by
  induction P with
  | nil => simp [mul, eval]
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    change eval (mulTerm i j c R ++ mul P R) p = _
    rw [eval_append, eval_mulTerm, ih, eval, add_mul]

private def consNonzero (i j : ℕ) (c : ℤ) (P : List Term) : List Term :=
  if c = 0 then P else (i, j, c) :: P

private theorem eval_consNonzero (i j : ℕ) (c : ℤ) (P : List Term) (p : Plane) :
    eval (consNonzero i j c P) p = (c : ℝ) * monomial i j p + eval P p := by
  by_cases h : c = 0
  · simp [h, consNonzero]
  · simp [h, consNonzero, eval]

private def insert (i j : ℕ) (c : ℤ) : List Term → List Term
  | [] => consNonzero i j c []
  | (k, l, d) :: P =>
    if i = k ∧ j = l then consNonzero k l (c + d) P
    else (k, l, d) :: insert i j c P

private theorem eval_insert (i j : ℕ) (c : ℤ) (P : List Term) (p : Plane) :
    eval (insert i j c P) p = (c : ℝ) * monomial i j p + eval P p := by
  induction P with
  | nil => exact eval_consNonzero i j c [] p
  | cons t P ih =>
    rcases t with ⟨k, l, d⟩
    by_cases h : i = k ∧ j = l
    · simp only [insert, if_pos h, eval_consNonzero, eval, Int.cast_add]
      rcases h with ⟨rfl, rfl⟩
      ring
    · simp only [insert, if_neg h, eval, ih]
      ring

private def insertTerm (P : List Term) (t : Term) : List Term :=
  insert t.1 t.2.1 t.2.2 P

/-- Combine entries with equal exponent pairs and omit zero coefficients. -/
def normalize (P : List Term) : List Term :=
  P.foldl insertTerm []

private theorem eval_foldl_insert (P R : List Term) (p : Plane) :
    eval (P.foldl insertTerm R) p = eval P p + eval R p := by
  induction P generalizing R with
  | nil => simp [eval]
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    simp only [List.foldl_cons, ih, insertTerm, eval_insert, eval]
    ring

theorem eval_normalize (P : List Term) (p : Plane) :
    eval (normalize P) p = eval P p := by
  rw [normalize, eval_foldl_insert, eval, add_zero]

private def rangeTerms (f : ℕ → List Term) : ℕ → List Term
  | 0 => []
  | n + 1 => f n ++ rangeTerms f n

private theorem eval_rangeTerms (f : ℕ → List Term) (n : ℕ) (p : Plane) :
    eval (rangeTerms f n) p = ∑ k ∈ Finset.range n, eval (f k) p := by
  induction n with
  | zero => simp [rangeTerms, eval]
  | succ n ih =>
    rw [rangeTerms, eval_append, ih, Finset.sum_range_succ, add_comm]

private def binomial (i : ℕ) : List Term :=
  rangeTerms (fun k => [(k, 0, (Nat.fast_choose i k : ℤ) * 5 ^ k * (-3) ^ (i - k))]) (i + 1)

private theorem eval_binomial (i : ℕ) (p : Plane) :
    eval (binomial i) p = (5 * p.1 - 3) ^ i := by
  rw [binomial, eval_rangeTerms, sub_eq_add_neg, add_pow]
  apply Finset.sum_congr rfl
  intro k _
  simp only [← Nat.choose_eq_fast_choose, eval, monomial, pow_zero, mul_one, add_zero, mul_pow]
  push_cast
  ring

private def literalCoeff (j i : ℕ) : ℤ :=
  (((OctagonResidualTrial.coefficients[j]?).getD #[])[i]?).getD 0

private def trialCore : List Term :=
  rangeTerms (fun j =>
    rangeTerms (fun i => mulTerm 0 j (literalCoeff j i * 5 ^ (26 - i)) (binomial i))
      (27 - 4 * j)) 7

private theorem clear_shift_denominator (i : ℕ) (hi : i ≤ 26) (s : ℝ) :
    (5 : ℝ) ^ (26 - i) * (5 * s - 3) ^ i = 5 ^ 26 * (s - 3 / 5) ^ i := by
  rw [show 5 * s - 3 = 5 * (s - 3 / 5) by ring, mul_pow, ← mul_assoc, ← pow_add,
    Nat.sub_add_cancel hi]

private theorem eval_trialCore (p : Plane) :
    eval trialCore p = (5 : ℝ) ^ 26 *
      ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range (27 - 4 * j),
        (literalCoeff j i : ℝ) * (p.1 - 3 / 5) ^ i * p.2 ^ j := by
  rw [trialCore, eval_rangeTerms, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_rangeTerms, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hle : i ≤ 26 := by
    have hlt := Finset.mem_range.mp hi
    omega
  simp only [eval_mulTerm, eval_binomial, monomial, pow_zero, one_mul, Int.cast_mul]
  push_cast
  calc
    _ = (literalCoeff j i : ℝ) * p.2 ^ j *
        ((5 : ℝ) ^ (26 - i) * (5 * p.1 - 3) ^ i) := by ring
    _ = _ := by
      rw [clear_shift_denominator i hle]
      ring

private def side : List Term :=
  [(0, 0, 4), (1, 0, -8), (2, 0, 5), (3, 0, -1), (0, 1, 1)]

private theorem eval_side (p : Plane) :
    eval side p = OctagonResidualTrial.sideFactor p.1 p.2 := by
  norm_num [side, eval, monomial, OctagonResidualTrial.sideFactor] <;> ring

/-- Integer trial table at scale 4 * 10^9 * 5^26. -/
def q : List Term := normalize (mul side (normalize trialCore))

noncomputable def trialScale : ℝ := 4000000000 * 5 ^ 26

theorem eval_q (p : Plane) : eval q p = trialScale * trialPolynomial p := by
  rw [q, eval_normalize, eval_mul, eval_normalize, eval_side, eval_trialCore]
  simp only [trialScale, trialPolynomial, OctagonResidualTrial.polynomial, literalCoeff]
  ring

private def partialSTerm (t : Term) : Term :=
  (t.1 - 1, t.2.1, t.2.2 * (t.1 : ℤ))

private def partialWTerm (t : Term) : Term :=
  (t.1, t.2.1 - 1, t.2.2 * (t.2.1 : ℤ))

private theorem monomial_diff (i j : ℕ) : Differentiable ℝ (monomial i j) := by
  unfold monomial
  fun_prop

private theorem eval_diff (P : List Term) : Differentiable ℝ (eval P) := by
  induction P with
  | nil => exact differentiable_const 0
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    change Differentiable ℝ (fun p => (c : ℝ) * monomial i j p + eval P p)
    exact ((monomial_diff i j).const_mul (c : ℝ)).add ih

private theorem fderiv_eval (P : List Term) (p v : Plane) :
    fderiv ℝ (eval P) p v =
      eval (P.map partialSTerm) p * v.1 + eval (P.map partialWTerm) p * v.2 := by
  induction P with
  | nil => simp [eval]
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    have h := (monomial_diff i j p).hasFDerivAt.const_mul (c : ℝ)
    change fderiv ℝ (fun x => (c : ℝ) * monomial i j x + eval P x) p v = _
    rw [fderiv_fun_add h.differentiableAt (eval_diff P p), h.fderiv]
    simp only [IsAddApply.add_apply, IsSMulApply.smul_apply, smul_eq_mul,
      derivative, ih, List.map_cons, partialSTerm, partialWTerm, eval, Int.cast_mul,
      Int.cast_natCast]
    ring

private theorem partialS_eval (P : List Term) :
    partialS (eval P) = eval (P.map partialSTerm) := by
  funext p
  simp [partialS, fderiv_eval]

private theorem partialW_eval (P : List Term) :
    partialW (eval P) = eval (P.map partialWTerm) := by
  funext p
  simp [partialW, fderiv_eval]

private theorem eval_unit (i j : ℕ) : eval [(i, j, 1)] = monomial i j := by
  funext p
  simp [eval]

private def eulerTable (P : List Term) : List Term :=
  P.map fun (i, j, c) => (i, j, c * (2 * (i : ℤ) + 8 * (j : ℤ)))

private theorem euler_eval (P : List Term) :
    invariantEuler (eval P) = eval (eulerTable P) := by
  funext p
  induction P with
  | nil =>
    simp only [invariantEuler, partialS_eval, partialW_eval]
    simp [eulerTable, eval]
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    have h := invariantEuler_monomial i j p
    rw [← eval_unit i j] at h
    change invariantEuler (eval ((i, j, c) :: P)) p =
      (↑(c * (2 * (i : ℤ) + 8 * (j : ℤ))) : ℝ) * monomial i j p + eval (eulerTable P) p
    rw [← ih]
    simp only [invariantEuler, partialS_eval, partialW_eval] at h ⊢
    simp only [List.map_cons, List.map_nil, partialSTerm, partialWTerm, eval,
      Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_ofNat, Int.cast_one,
      one_mul, add_zero] at h ⊢
    linear_combination (c : ℝ) * h

private def laplacianTerms (t : Term) : List Term :=
  let (i, j, c) := t
  [(i - 1, j, c * (4 * (i : ℤ) ^ 2 + 32 * (i : ℤ) * (j : ℤ))),
   (i + 3, j - 1, c * (4 * (j : ℤ) ^ 2 - 2 * (j : ℤ)))]

private def laplacianTable (P : List Term) : List Term :=
  P.flatMap laplacianTerms

private theorem laplacian_eval (P : List Term) (p : Plane) :
    invariantLaplacian (eval P) p = eval (laplacianTable P) p := by
  induction P with
  | nil =>
    simp only [invariantLaplacian, partialS_eval, partialW_eval]
    simp [laplacianTable, eval]
  | cons t P ih =>
    rcases t with ⟨i, j, c⟩
    have h := invariantLaplacian_monomial i j p
    rw [← eval_unit i j] at h
    change invariantLaplacian (eval ((i, j, c) :: P)) p =
      eval (laplacianTerms (i, j, c) ++ laplacianTable P) p
    rw [eval_append, ← ih]
    simp only [invariantLaplacian, partialS_eval, partialW_eval] at h ⊢
    simp only [List.map_cons, List.map_nil, partialSTerm, partialWTerm, laplacianTerms,
      eval, Int.cast_mul,
      Int.cast_add, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_one, one_mul, add_zero] at h ⊢
    linear_combination (c : ℝ) * h

private theorem fderiv_scale (c : ℝ) {F : Plane → ℝ} (hF : Differentiable ℝ F)
    (p v : Plane) : fderiv ℝ (fun x => c * F x) p v = c * fderiv ℝ F p v := by
  rw [((hF p).hasFDerivAt.const_mul c).fderiv] <;> rfl

private theorem partialS_scale (c : ℝ) {F : Plane → ℝ} (hF : Differentiable ℝ F) :
    partialS (fun p => c * F p) = fun p => c * partialS F p :=
  funext fun p => fderiv_scale c hF p (1, 0)

private theorem partialW_scale (c : ℝ) {F : Plane → ℝ} (hF : Differentiable ℝ F) :
    partialW (fun p => c * F p) = fun p => c * partialW F p :=
  funext fun p => fderiv_scale c hF p (0, 1)

private theorem euler_scale (c : ℝ) {F : Plane → ℝ} (hF : Differentiable ℝ F) :
    invariantEuler (fun p => c * F p) = fun p => c * invariantEuler F p := by
  funext p
  simp only [invariantEuler, partialS_scale c hF, partialW_scale c hF]
  ring

private theorem partial_smooth {F : Plane → ℝ} (hF : ContDiff ℝ 2 F) (v : Plane) :
    ContDiff ℝ 1 (fun p => fderiv ℝ F p v) :=
  (hF.fderiv_right (by norm_num)).clm_apply contDiff_const

private theorem laplacian_scale (c : ℝ) {F : Plane → ℝ} (hF : ContDiff ℝ 2 F) (p : Plane) :
    invariantLaplacian (fun x => c * F x) p = c * invariantLaplacian F p := by
  have hD := hF.differentiable (by norm_num)
  have hS : Differentiable ℝ (partialS F) :=
    (partial_smooth hF (1, 0)).differentiable (by norm_num)
  have hW : Differentiable ℝ (partialW F) :=
    (partial_smooth hF (0, 1)).differentiable (by norm_num)
  simp only [invariantLaplacian, partialS_scale c hD, partialW_scale c hD, partialS_scale c hS,
    partialW_scale c hS, partialW_scale c hW]
  ring

private theorem trialEuler_diff : Differentiable ℝ (invariantEuler trialPolynomial) := by
  have hS : ContDiff ℝ 1 (partialS trialPolynomial) :=
    partial_smooth trialPolynomial_smooth (1, 0)
  have hW : ContDiff ℝ 1 (partialW trialPolynomial) :=
    partial_smooth trialPolynomial_smooth (0, 1)
  have he : ContDiff ℝ 1 (invariantEuler trialPolynomial) := by
    unfold invariantEuler
    fun_prop
  exact he.differentiable (by norm_num)

private def eulerPartTable (P : List Term) : List Term :=
  eulerTable (eulerTable P) ++ mulTerm 0 0 4 (eulerTable P)

private theorem eval_q_eulerPart (p : Plane) :
    eval (eulerPartTable q) p =
      trialScale * (invariantEuler (invariantEuler trialPolynomial) p +
        4 * invariantEuler trialPolynomial p) := by
  have hq : eval q = fun x => trialScale * trialPolynomial x := funext eval_q
  have hD := trialPolynomial_smooth.differentiable (by norm_num)
  simp only [eulerPartTable, eval_append, eval_mulTerm, ← euler_eval, hq,
    euler_scale trialScale hD, euler_scale trialScale trialEuler_diff,
    monomial, pow_zero, mul_one, Int.cast_ofNat]
  ring

private theorem eval_q_laplacian (p : Plane) :
    eval (laplacianTable q) p = trialScale * invariantLaplacian trialPolynomial p := by
  have hq : eval q = fun x => trialScale * trialPolynomial x := funext eval_q
  rw [← laplacian_eval, hq, laplacian_scale trialScale trialPolynomial_smooth]

/-- The integer multiplier for the shifted-load tables, in addition to the trial scale. -/
def residualScale : ℤ := 800000000

noncomputable def zStar : ℝ := 383888726 / 100000000

/-- Integer table for the rational shifted-load term. -/
def a : List Term := normalize
  (mulTerm 0 0 residualScale (eulerPartTable q) ++
   mulTerm 1 0 residualScale (laplacianTable q) ++
   mulTerm 0 0 (8 * (3 * 100000000 - 383888726)) q)

/-- Integer table for the coefficient of sqrt 2 in the shifted load. -/
def b : List Term := normalize
  (mulTerm 0 0 (-residualScale) (laplacianTable q) ++
   mulTerm 1 0 (-400000000) (eulerPartTable q) ++
   mulTerm 1 0 (-15 * 100000000) q)

theorem eval_a (p : Plane) :
    eval a p = (residualScale : ℝ) * trialScale * residualA zStar p := by
  change eval a p = (residualScale : ℝ) * trialScale *
    (invariantEuler (invariantEuler trialPolynomial) p + 4 * invariantEuler trialPolynomial p +
      p.1 * invariantLaplacian trialPolynomial p + (3 - zStar) * trialPolynomial p)
  simp only [a, eval_normalize, eval_append, eval_mulTerm, eval_q_eulerPart,
    eval_q_laplacian, eval_q, monomial, pow_zero, pow_one, mul_one, one_mul]
  norm_num [residualScale, zStar] <;> ring

theorem eval_b (p : Plane) :
    eval b p = (residualScale : ℝ) * trialScale * residualB p := by
  change eval b p = (residualScale : ℝ) * trialScale *
    (-invariantLaplacian trialPolynomial p -
      p.1 * (invariantEuler (invariantEuler trialPolynomial) p +
        4 * invariantEuler trialPolynomial p) / 2 -
      (15 / 8) * p.1 * trialPolynomial p)
  simp only [b, eval_normalize, eval_append, eval_mulTerm, eval_q_eulerPart,
    eval_q_laplacian, eval_q, monomial, pow_zero, pow_one, mul_one, one_mul]
  norm_num [residualScale] <;> ring

end Bolza.KYBall.KleinResidualPolynomialTable

#print axioms Bolza.KYBall.KleinResidualPolynomialTable.eval_q
#print axioms Bolza.KYBall.KleinResidualPolynomialTable.eval_a
#print axioms Bolza.KYBall.KleinResidualPolynomialTable.eval_b
