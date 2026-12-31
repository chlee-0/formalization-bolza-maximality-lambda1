/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiIntervalArithmetic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Outward rounding to the exact coordinate check's dyadic grid. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiDyadicRounding

open S33PsiIntervalArithmetic (Interval)

def scale : ℤ := 2 ^ 32

def lowerNumerator (x : ℚ) : ℤ :=
  x.num * scale / (x.den : ℤ)

def lowerEndpoint (x : ℚ) : ℚ :=
  (lowerNumerator x : ℚ) / (scale : ℚ)

def roundOut (a : Interval) : Interval :=
  ⟨lowerEndpoint a.lo, -lowerEndpoint (-a.hi)⟩

/-- Euclidean quotient rounding is downward for either sign of the numerator. -/
theorem lowerEndpoint_le (x : ℚ) : lowerEndpoint x ≤ x := by
  have hd : (0 : ℤ) < (x.den : ℤ) := by exact_mod_cast x.den_pos
  have hR := Int.emod_nonneg (x.num * scale) hd.ne'
  rw [Int.emod_def] at hR
  have hZ : lowerNumerator x * (x.den : ℤ) ≤ x.num * scale := by
    simpa only [lowerNumerator, mul_comm] using sub_nonneg.mp hR
  have hQ : (lowerNumerator x : ℚ) * (x.den : ℚ) ≤ (x.num : ℚ) * (scale : ℚ) := by
    exact_mod_cast hZ
  have hDen : (0 : ℚ) < (x.den : ℚ) := by exact_mod_cast x.den_pos
  apply (div_le_iff₀ (by norm_num [scale] : (0 : ℚ) < (scale : ℚ))).2
  calc
    _ ≤ (x.num : ℚ) * (scale : ℚ) / (x.den : ℚ) := (le_div_iff₀ hDen).2 hQ
    _ = ((x.num : ℚ) / (x.den : ℚ)) * (scale : ℚ) := by ring
    _ = x * (scale : ℚ) := by rw [Rat.num_div_den x]

/-- A rounded interval contains every point of its exact rational predecessor. -/
theorem contains_roundOut {a : Interval} {x : ℝ} (hx : a.Contains x) :
    (roundOut a).Contains x := by
  apply Interval.contains_weaken hx
  · exact lowerEndpoint_le a.lo
  · change a.hi ≤ -lowerEndpoint (-a.hi)
    simpa only [neg_neg] using neg_le_neg (lowerEndpoint_le (-a.hi))

end Bolza.S33PsiDyadicRounding

#print axioms Bolza.S33PsiDyadicRounding.lowerEndpoint_le
#print axioms Bolza.S33PsiDyadicRounding.contains_roundOut
