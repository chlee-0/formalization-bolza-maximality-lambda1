/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.HyperbolicTaylor

open Finset
open scoped BigOperators

/-- The unrounded term at degree `n` in the scalar evaluator. -/
noncomputable def term (x : ℝ) (n : ℕ) : ℝ := x ^ n / (n.factorial : ℝ)

private theorem term_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 0 ≤ term x n :=
  div_nonneg (pow_nonneg hx n) (Nat.cast_nonneg _)

private theorem term_succ_le_half {x : ℝ} (hx : 0 ≤ x) (h4 : x ≤ 4)
    {n : ℕ} (hn : 60 ≤ n) : term x (n + 1) ≤ term x n * (1 / 2) := by
  have hden : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
  have hfac : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hn' : (60 : ℝ) ≤ n := by exact_mod_cast hn
  have hratio : x / ((n + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    apply (div_le_iff₀ hden).2
    push_cast
    linarith only [hn', h4]
  have heq : term x (n + 1) = term x n * (x / ((n + 1 : ℕ) : ℝ)) := by
    simp only [term, pow_succ, Nat.factorial_succ, Nat.cast_mul]
    field_simp
  rw [heq]
  exact mul_le_mul_of_nonneg_left hratio (term_nonneg hx n)

private theorem term_from60_le {x : ℝ} (hx : 0 ≤ x) (h4 : x ≤ 4) (m : ℕ) :
    term x (60 + m) ≤ term x 60 * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, pow_succ, ← mul_assoc]
    exact (term_succ_le_half hx h4 (by omega)).trans
      (mul_le_mul_of_nonneg_right ih (by norm_num))

private theorem term_late_le {x : ℝ} (hx : 0 ≤ x) (h4 : x ≤ 4)
    {n k : ℕ} (hk : 61 + n ≤ k) :
    term x k ≤ (term x 60 * (1 / 2)) * (1 / 2 : ℝ) ^ n := by
  let d := k - (61 + n)
  have hk' : k = 60 + (n + 1 + d) := by dsimp only [d]; omega
  rw [hk']
  refine (term_from60_le hx h4 _).trans ?_
  rw [pow_add, ← mul_assoc]
  have hpow : (1 / 2 : ℝ) ^ d ≤ 1 :=
    pow_le_one₀ (by norm_num) (by norm_num)
  calc
    term x 60 * (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) ^ d ≤
        term x 60 * (1 / 2 : ℝ) ^ (n + 1) :=
      mul_le_of_le_one_right (mul_nonneg (term_nonneg hx 60) (by positivity)) hpow
    _ = (term x 60 * (1 / 2)) * (1 / 2 : ℝ) ^ n := by rw [pow_succ]; ring

private theorem partial_sum_bounds {x y : ℝ} (hx : 0 ≤ x) (h4 : x ≤ 4)
    (a : ℕ → ℕ) (N : ℕ) (hSum : HasSum (fun n => term x (a n)) y)
    (hIndex : ∀ n, 61 + n ≤ a (n + N)) :
    (∑ n ∈ range N, term x (a n)) ≤ y ∧ y ≤ (∑ n ∈ range N, term x (a n)) + term x 60 := by
  have hs := hSum.summable
  constructor
  · rw [← hSum.tsum_eq]
    exact hs.sum_le_tsum _ fun n _ => term_nonneg hx (a n)
  · have hTail := (summable_nat_add_iff N).2 hs
    have hGeo : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
      summable_geometric_of_abs_lt_one (by norm_num)
    have hBound := hTail.tsum_le_tsum (fun n => term_late_le hx h4 (hIndex n))
      (hGeo.mul_left (term x 60 * (1 / 2)))
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hBound
    have hTailLe : (∑' n : ℕ, term x (a (n + N))) ≤ term x 60 := by
      convert hBound using 1
      ring
    rw [← hSum.tsum_eq, ← hs.sum_add_tsum_nat_add N]
    exact add_le_add_right hTailLe _

/-- Cosh through degree 60, with the degree-60 term as a common remainder cap. -/
theorem cosh_bounds {x : ℝ} (hx : 0 ≤ x) (h4 : x ≤ 4) :
    (∑ n ∈ range 31, term x (2 * n)) ≤ Real.cosh x ∧
      Real.cosh x ≤ (∑ n ∈ range 31, term x (2 * n)) + term x 60 :=
  partial_sum_bounds hx h4 (fun n => 2 * n) 31 (Real.hasSum_cosh x) (fun n => by omega)

/-- Sinh through degree 59, with the same degree-60 remainder cap. -/
theorem sinh_bounds {x : ℝ} (hx : 0 ≤ x) (h4 : x ≤ 4) :
    (∑ n ∈ range 30, term x (2 * n + 1)) ≤ Real.sinh x ∧
      Real.sinh x ≤ (∑ n ∈ range 30, term x (2 * n + 1)) + term x 60 :=
  partial_sum_bounds hx h4 (fun n => 2 * n + 1) 30 (Real.hasSum_sinh x) (fun n => by omega)

end Bolza.KYFiniteReplay.HyperbolicTaylor

#print axioms Bolza.KYFiniteReplay.HyperbolicTaylor.cosh_bounds
#print axioms Bolza.KYFiniteReplay.HyperbolicTaylor.sinh_bounds
