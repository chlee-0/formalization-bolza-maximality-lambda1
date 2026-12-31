/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.HyperbolicTaylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.HyperbolicRounding

open Finset
open HyperbolicTaylor (term)
open scoped BigOperators

/-- Integer units used for each intermediate term in the hyperbolic evaluator. -/
def scale : ℕ := 2 ^ 96

def lowerStep (lower argLower n : ℕ) : ℕ := lower * argLower / ((n + 1) * scale)

def upperStep (upper argUpper n : ℕ) : ℕ :=
  let denominator := (n + 1) * scale
  (upper * argUpper + denominator - 1) / denominator

private theorem le_ceil_mul (a d : ℕ) (hd : 0 < d) :
    a ≤ ((a + d - 1) / d) * d := by
  have hremainder := Nat.mod_lt (a + d - 1) hd
  have hdivision := Nat.mod_add_div (a + d - 1) d
  rw [Nat.mul_comm d] at hdivision
  omega

/-- If both the argument and degree-`n` term are enclosed in scaled
integer units, the two directed divisions enclose the next term. -/
theorem step_contains {x : ℝ} {n lo hi xl xh : ℕ}
    (hx : 0 ≤ x)
    (hxl : (xl : ℝ) ≤ scale * x) (hxh : scale * x ≤ (xh : ℝ))
    (hlo : (lo : ℝ) ≤ scale * term x n) (hhi : scale * term x n ≤ (hi : ℝ)) :
    (lowerStep lo xl n : ℝ) ≤ scale * term x (n + 1) ∧
      scale * term x (n + 1) ≤ (upperStep hi xh n : ℝ) := by
  let d := (n + 1) * scale
  have hd : 0 < d := by dsimp [d, scale]; positivity
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have hf : 0 < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hterm : 0 ≤ term x n := div_nonneg (pow_nonneg hx n) hf.le
  have hid : scale * term x (n + 1) * (d : ℝ) = (scale * term x n) * (scale * x) := by
    simp only [d, term, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hnR : 0 < (n : ℝ) + 1 := by positivity
    field_simp <;> ring
  constructor
  · refine le_of_mul_le_mul_right ?_ hdR
    rw [hid]
    have hdir : (lowerStep lo xl n : ℝ) * (d : ℝ) ≤ (lo : ℝ) * (xl : ℝ) := by
      change ((lo * xl / d : ℕ) : ℝ) * (d : ℝ) ≤ (lo : ℝ) * (xl : ℝ)
      exact_mod_cast Nat.div_mul_le_self (lo * xl) d
    exact hdir.trans (mul_le_mul hlo hxl (Nat.cast_nonneg _) (mul_nonneg hs.le hterm))
  · refine le_of_mul_le_mul_right ?_ hdR
    rw [hid]
    have hdir : (hi : ℝ) * (xh : ℝ) ≤ (upperStep hi xh n : ℝ) * (d : ℝ) := by
      change (hi : ℝ) * (xh : ℝ) ≤ (((hi * xh + d - 1) / d : ℕ) : ℝ) * (d : ℝ)
      exact_mod_cast le_ceil_mul (hi * xh) d hd
    exact (mul_le_mul hhi hxh (mul_nonneg hs.le hx) (Nat.cast_nonneg _)).trans hdir

/-- Scaled bounds for a term of the Taylor series, before taking the parity sums. -/
def bounds (xl xh : ℕ) : ℕ → ℕ × ℕ
  | 0 => (scale, scale)
  | n + 1 =>
      let b := bounds xl xh n
      (lowerStep b.1 xl n, upperStep b.2 xh n)

theorem bounds_contains {x : ℝ} {xl xh : ℕ} (hx : 0 ≤ x)
    (hxl : (xl : ℝ) ≤ scale * x) (hxh : scale * x ≤ (xh : ℝ)) (n : ℕ) :
    ((bounds xl xh n).1 : ℝ) ≤ scale * term x n ∧
      scale * term x n ≤ ((bounds xl xh n).2 : ℝ) := by
  induction n with
  | zero => simp [bounds, term]
  | succ n ih => exact step_contains hx hxl hxh ih.1 ih.2

/-- Sum the directed terms of the selected parity. The upper endpoint
also adds the directed upper bound for the degree-60 remainder
and the extra unit in the exported evaluator. -/
def parityBounds (xl xh count parity : ℕ) : ℕ × ℕ :=
  (∑ i ∈ range count, (bounds xl xh (2 * i + parity)).1,
   (∑ i ∈ range count, (bounds xl xh (2 * i + parity)).2) + (bounds xl xh 60).2 + 1)

private theorem parity_contains {x y : ℝ} {xl xh count parity : ℕ}
    (hx : 0 ≤ x) (hxl : (xl : ℝ) ≤ scale * x) (hxh : scale * x ≤ (xh : ℝ))
    (hL : (∑ i ∈ range count, term x (2 * i + parity)) ≤ y)
    (hU : y ≤ (∑ i ∈ range count, term x (2 * i + parity)) + term x 60) :
    ((parityBounds xl xh count parity).1 : ℝ) ≤ scale * y ∧
      scale * y ≤ ((parityBounds xl xh count parity).2 : ℝ) := by
  have hs : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hL hs)
    simp only [parityBounds, Nat.cast_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (bounds_contains hx hxl hxh (2 * i + parity)).1
  · refine (mul_le_mul_of_nonneg_left hU hs).trans ?_
    simp only [parityBounds, Nat.cast_add, Nat.cast_sum, Nat.cast_one, mul_add, Finset.mul_sum]
    refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
    exact add_le_add
      (Finset.sum_le_sum fun i _ => (bounds_contains hx hxl hxh (2 * i + parity)).2)
      (bounds_contains hx hxl hxh 60).2

theorem cosh_contains {x : ℝ} {xl xh : ℕ} (hx : 0 ≤ x) (h4 : x ≤ 4)
    (hxl : (xl : ℝ) ≤ scale * x) (hxh : scale * x ≤ (xh : ℝ)) :
    ((parityBounds xl xh 31 0).1 : ℝ) ≤ scale * Real.cosh x ∧
      scale * Real.cosh x ≤ ((parityBounds xl xh 31 0).2 : ℝ) := by
  have h := HyperbolicTaylor.cosh_bounds hx h4
  exact parity_contains hx hxl hxh (by simpa only [add_zero] using h.1)
    (by simpa only [add_zero] using h.2)

theorem sinh_contains {x : ℝ} {xl xh : ℕ} (hx : 0 ≤ x) (h4 : x ≤ 4)
    (hxl : (xl : ℝ) ≤ scale * x) (hxh : scale * x ≤ (xh : ℝ)) :
    ((parityBounds xl xh 30 1).1 : ℝ) ≤ scale * Real.sinh x ∧
      scale * Real.sinh x ≤ ((parityBounds xl xh 30 1).2 : ℝ) := by
  have h := HyperbolicTaylor.sinh_bounds hx h4
  exact parity_contains hx hxl hxh h.1 h.2

end Bolza.KYFiniteReplay.HyperbolicRounding

#print axioms Bolza.KYFiniteReplay.HyperbolicRounding.step_contains
#print axioms Bolza.KYFiniteReplay.HyperbolicRounding.bounds_contains
#print axioms Bolza.KYFiniteReplay.HyperbolicRounding.cosh_contains
#print axioms Bolza.KYFiniteReplay.HyperbolicRounding.sinh_contains
