/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.HyperbolicTaylor
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.PhaseTaylor

open Finset
open HyperbolicTaylor (term)
open scoped BigOperators

/-- The signed tail is bounded by the tail of the same nonnegative
terms. This reuses the bound for the corresponding hyperbolic series. -/
private theorem signed_tail {x u v : ℝ} (hx : 0 ≤ x) (degree : ℕ → ℕ) (N : ℕ)
    (hu : HasSum (fun n => term x (degree n)) u)
    (hv : HasSum (fun n => (-1 : ℝ) ^ n * term x (degree n)) v)
    (hTail : u ≤ (∑ n ∈ range N, term x (degree n)) + term x 60) :
    |v - ∑ n ∈ range N, (-1 : ℝ) ^ n * term x (degree n)| ≤ term x 60 := by
  let f (n : ℕ) := (-1 : ℝ) ^ n * term x (degree n)
  have hnorm (n : ℕ) : ‖f n‖ = term x (degree n) := by
    have hterm : 0 ≤ term x (degree n) :=
      div_nonneg (pow_nonneg hx _) (Nat.cast_nonneg _)
    simp only [f, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
      one_mul, abs_of_nonneg hterm]
  have ht : Summable (fun n : ℕ => ‖f (n + N)‖) := by
    simpa only [hnorm] using (summable_nat_add_iff N).2 hu.summable
  change |v - ∑ n ∈ range N, f n| ≤ term x 60
  rw [← hv.tsum_eq, ← hv.summable.sum_add_tsum_nat_add N, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm ht).trans ?_
  simp only [hnorm]
  rw [← hu.tsum_eq, ← hu.summable.sum_add_tsum_nat_add N] at hTail
  linarith only [hTail]

theorem cos_remainder {x : ℝ} (hx : 0 ≤ x) (h4 : x ≤ 4) :
    |Real.cos x - ∑ n ∈ range 31, (-1 : ℝ) ^ n * term x (2 * n)| ≤ term x 60 :=
  signed_tail hx (fun n => 2 * n) 31 (Real.hasSum_cosh x)
    (by simpa only [term, mul_div_assoc] using Real.hasSum_cos x)
    (HyperbolicTaylor.cosh_bounds hx h4).2

theorem sin_remainder {x : ℝ} (hx : 0 ≤ x) (h4 : x ≤ 4) :
    |Real.sin x - ∑ n ∈ range 30, (-1 : ℝ) ^ n * term x (2 * n + 1)| ≤ term x 60 :=
  signed_tail hx (fun n => 2 * n + 1) 30 (Real.hasSum_sinh x)
    (by simpa only [term, mul_div_assoc] using Real.hasSum_sin x)
    (HyperbolicTaylor.sinh_bounds hx h4).2

end Bolza.KYFiniteReplay.PhaseTaylor

#print axioms Bolza.KYFiniteReplay.PhaseTaylor.cos_remainder
#print axioms Bolza.KYFiniteReplay.PhaseTaylor.sin_remainder
