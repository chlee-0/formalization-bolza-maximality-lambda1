/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Trace classification in `ℤ[√2]`.

Let `x = m + n√2` with integers `m, n`. If the Galois conjugate satisfies
`|m - n√2| ≤ 1`, then either `x ∈ {0, 1, -1}` or `|x| ≥ 1 + √2`.
This is the arithmetic step of the Bolza trace bound; no group is used. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.BolzaTraceArithmetic

private theorem sqrt_two_bounds : (7 / 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have h0 := Real.sqrt_nonneg (2 : ℝ)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor <;> nlinarith

/-- The classification of `m + n√2` by its conjugate. -/
theorem classification (m n : ℤ) (h : |(m : ℝ) - n * Real.sqrt 2| ≤ 1) :
    (n = 0 ∧ (m = 0 ∨ m = 1 ∨ m = -1)) ∨ 1 + Real.sqrt 2 ≤ |(m : ℝ) + n * Real.sqrt 2| := by
  obtain ⟨hl, hu⟩ := abs_le.mp h
  obtain ⟨hs1, hs2⟩ := sqrt_two_bounds
  rcases lt_trichotomy n 0 with hn | hn | hn
  · -- `n ≤ -1`: then `m ≤ n√2 + 1 < 0`, so `m ≤ -1`.
    right
    have hn1 : n ≤ -1 := by omega
    have hn' : (n : ℝ) ≤ -1 := by exact_mod_cast hn1
    have hm0 : (m : ℝ) < 0 := by nlinarith
    have hm : (m : ℝ) ≤ -1 := by
      have h0 : m < 0 := by exact_mod_cast hm0
      have h1 : m ≤ -1 := by omega
      exact_mod_cast h1
    have hneg : (m : ℝ) + n * Real.sqrt 2 ≤ -(1 + Real.sqrt 2) := by nlinarith
    rw [abs_of_neg (by linarith)]
    linarith
  · -- `n = 0`: then `|m| ≤ 1`.
    left
    subst hn
    refine ⟨rfl, ?_⟩
    have h1 : (m : ℝ) ≤ 1 := by simpa using hu
    have h2 : (-1 : ℝ) ≤ m := by simpa using hl
    have i1 : m ≤ 1 := by exact_mod_cast h1
    have i2 : -1 ≤ m := by exact_mod_cast h2
    omega
  · -- `n ≥ 1`: then `m ≥ n√2 - 1 > 0`, so `m ≥ 1`.
    right
    have hn1 : 1 ≤ n := by omega
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    have hm0 : (0 : ℝ) < m := by nlinarith
    have hm : (1 : ℝ) ≤ m := by
      have h0 : 0 < m := by exact_mod_cast hm0
      have h1 : 1 ≤ m := by omega
      exact_mod_cast h1
    have hpos : 1 + Real.sqrt 2 ≤ (m : ℝ) + n * Real.sqrt 2 := by nlinarith
    rw [abs_of_pos (by linarith)]
    exact hpos

end Bolza.BolzaTraceArithmetic

#print axioms Bolza.BolzaTraceArithmetic.classification
