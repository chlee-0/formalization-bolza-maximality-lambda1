/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.HyperbolicRounding
import Bolza.KYFiniteReplay.PhaseTaylor
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.PhaseRounding

open Finset
open HyperbolicTaylor (term)
open HyperbolicRounding (bounds bounds_contains scale)
open scoped BigOperators

/-- Directed integer endpoints for one alternating term. -/
def signedBounds (xl xh i parity : ℕ) : ℤ × ℤ :=
  let b := bounds xl xh (2 * i + parity)
  if i % 2 = 0 then ((b.1 : ℤ), (b.2 : ℤ)) else (-(b.2 : ℤ), -(b.1 : ℤ))

private theorem sign_pow (i : ℕ) : (-1 : ℝ) ^ i = if i % 2 = 0 then 1 else -1 := by
  have hi : i = 2 * (i / 2) + i % 2 := (Nat.mod_add_div i 2).symm.trans (Nat.add_comm _ _)
  calc
    (-1 : ℝ) ^ i = (-1 : ℝ) ^ (2 * (i / 2) + i % 2) := congrArg (fun n : ℕ => (-1 : ℝ) ^ n) hi
    _ = (-1 : ℝ) ^ (i % 2) := by rw [pow_add, pow_mul]; norm_num
    _ = _ := by
      by_cases h : i % 2 = 0
      · simp [h]
      · have h₁ : i % 2 = 1 := by omega
        simp [h₁]

private theorem signed_contains {x : ℝ} {xl xh : ℕ} (hx : 0 ≤ x)
    (hxl : (xl : ℝ) ≤ scale * x) (hxh : scale * x ≤ (xh : ℝ)) (i parity : ℕ) :
    ((signedBounds xl xh i parity).1 : ℝ) ≤ scale * ((-1 : ℝ) ^ i * term x (2 * i + parity)) ∧
      scale * ((-1 : ℝ) ^ i * term x (2 * i + parity)) ≤ ((signedBounds xl xh i parity).2 : ℝ) := by
  have h := bounds_contains hx hxl hxh (2 * i + parity)
  by_cases he : i % 2 = 0
  · simpa only [signedBounds, sign_pow, if_pos he, Int.cast_natCast, one_mul] using h
  · simp only [signedBounds, sign_pow, if_neg he, Int.cast_neg, Int.cast_natCast, neg_one_mul, mul_neg]
    exact ⟨neg_le_neg h.2, neg_le_neg h.1⟩

/-- The upper bound on the degree-60 term widens both sides of the
signed sum. This is the evaluator at units `2^-96`, before any outward
reduction of precision. -/
def phaseBounds (xl xh count parity : ℕ) : ℤ × ℤ :=
  let tail := (bounds xl xh 60).2
  ((∑ i ∈ range count, (signedBounds xl xh i parity).1) - (tail : ℤ),
   (∑ i ∈ range count, (signedBounds xl xh i parity).2) + (tail : ℤ))

private theorem phase_contains {x y : ℝ} {xl xh count parity : ℕ}
    (hx : 0 ≤ x) (hxl : (xl : ℝ) ≤ scale * x) (hxh : scale * x ≤ (xh : ℝ))
    (h : |y - ∑ n ∈ range count, (-1 : ℝ) ^ n * term x (2 * n + parity)| ≤ term x 60) :
    ((phaseBounds xl xh count parity).1 : ℝ) ≤ scale * y ∧
      scale * y ≤ ((phaseBounds xl xh count parity).2 : ℝ) := by
  let S := ∑ n ∈ range count, (-1 : ℝ) ^ n * term x (2 * n + parity)
  have hsumL : (∑ i ∈ range count, ((signedBounds xl xh i parity).1 : ℝ)) ≤ scale * S := by
    dsimp only [S]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (signed_contains hx hxl hxh i parity).1
  have hsumU : scale * S ≤ ∑ i ∈ range count, ((signedBounds xl xh i parity).2 : ℝ) := by
    dsimp only [S]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => (signed_contains hx hxl hxh i parity).2
  have htail := (bounds_contains hx hxl hxh 60).2
  have hs : 0 ≤ (scale : ℝ) := Nat.cast_nonneg _
  change |y - S| ≤ term x 60 at h
  have hhL := mul_le_mul_of_nonneg_left (abs_le.mp h).1 hs
  have hhU := mul_le_mul_of_nonneg_left (abs_le.mp h).2 hs
  simp only [phaseBounds, Int.cast_sub, Int.cast_add, Int.cast_sum, Int.cast_natCast]
  rw [mul_neg, mul_sub] at hhL
  rw [mul_sub] at hhU
  exact ⟨by linarith only [hsumL, hhL, htail], by linarith only [hsumU, hhU, htail]⟩

theorem cos_contains {x : ℝ} {xl xh : ℕ} (hx : 0 ≤ x) (h4 : x ≤ 4)
    (hxl : (xl : ℝ) ≤ scale * x) (hxh : scale * x ≤ (xh : ℝ)) :
    ((phaseBounds xl xh 31 0).1 : ℝ) ≤ scale * Real.cos x ∧
      scale * Real.cos x ≤ ((phaseBounds xl xh 31 0).2 : ℝ) :=
  phase_contains hx hxl hxh (by simpa only [add_zero] using PhaseTaylor.cos_remainder hx h4)

theorem sin_contains {x : ℝ} {xl xh : ℕ} (hx : 0 ≤ x) (h4 : x ≤ 4)
    (hxl : (xl : ℝ) ≤ scale * x) (hxh : scale * x ≤ (xh : ℝ)) :
    ((phaseBounds xl xh 30 1).1 : ℝ) ≤ scale * Real.sin x ∧
      scale * Real.sin x ≤ ((phaseBounds xl xh 30 1).2 : ℝ) :=
  phase_contains hx hxl hxh (PhaseTaylor.sin_remainder hx h4)

end Bolza.KYFiniteReplay.PhaseRounding

#print axioms Bolza.KYFiniteReplay.PhaseRounding.cos_contains
#print axioms Bolza.KYFiniteReplay.PhaseRounding.sin_contains
