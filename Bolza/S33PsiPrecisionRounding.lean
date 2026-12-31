/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiIntervalArithmetic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Precision-selectable outward rounding of rational S33 intervals. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiPrecisionRounding

open S33PsiIntervalArithmetic (Interval)

/-- The grid denominator is a positive integer power of two in the rationals. -/
def grid (bits : ℕ) : ℚ := 2 ^ bits

def lowerEndpoint (bits : ℕ) (x : ℚ) : ℚ :=
  (⌊x * grid bits⌋ : ℚ) / grid bits

def roundOut (bits : ℕ) (a : Interval) : Interval :=
  ⟨lowerEndpoint bits a.lo, -lowerEndpoint bits (-a.hi)⟩

private theorem lowerEndpoint_bounds (bits : ℕ) (x : ℚ) :
    lowerEndpoint bits x ≤ x ∧ x < lowerEndpoint bits x + 1 / grid bits := by
  have hg : 0 < grid bits := pow_pos (by norm_num : (0 : ℚ) < 2) _
  have hFloor : (⌊x * grid bits⌋ : ℚ) ≤ x * grid bits ∧
      x * grid bits < (⌊x * grid bits⌋ : ℚ) + 1 := Int.floor_eq_iff.mp rfl
  refine ⟨(div_le_iff₀ hg).2 hFloor.1, ?_⟩
  calc
    x < ((⌊x * grid bits⌋ : ℚ) + 1) / grid bits := (lt_div_iff₀ hg).2 hFloor.2
    _ = lowerEndpoint bits x + 1 / grid bits := by simp only [lowerEndpoint, add_div]

/-- Each endpoint moves outwards by less than one step, for either sign. -/
theorem endpoint_bounds (bits : ℕ) (a : Interval) :
    a.lo - 1 / grid bits < (roundOut bits a).lo ∧ (roundOut bits a).lo ≤ a.lo ∧
      a.hi ≤ (roundOut bits a).hi ∧ (roundOut bits a).hi < a.hi + 1 / grid bits := by
  obtain ⟨hL, hL'⟩ := lowerEndpoint_bounds bits a.lo
  obtain ⟨hU, hU'⟩ := lowerEndpoint_bounds bits (-a.hi)
  refine ⟨?_, hL, ?_, ?_⟩
  · change a.lo - 1 / grid bits < lowerEndpoint bits a.lo
    linarith only [hL']
  · change a.hi ≤ -lowerEndpoint bits (-a.hi)
    simpa only [neg_neg] using neg_le_neg hU
  · change -lowerEndpoint bits (-a.hi) < a.hi + 1 / grid bits
    linarith only [hU']

theorem contains_roundOut (bits : ℕ) {a : Interval} {x : ℝ} (h : a.Contains x) :
    (roundOut bits a).Contains x :=
  Interval.contains_weaken h (endpoint_bounds bits a).2.1 (endpoint_bounds bits a).2.2.1

theorem width_lt (bits : ℕ) (a : Interval) :
    (roundOut bits a).hi - (roundOut bits a).lo < a.hi - a.lo + 2 / grid bits := by
  obtain ⟨hL, _, _, hU⟩ := endpoint_bounds bits a
  have hStep : (2 : ℚ) / grid bits = 1 / grid bits + 1 / grid bits := by
    rw [← add_div] <;> norm_num
  linarith only [hL, hU, hStep]

/-- Apply the selected grid after the existing rational interval multiplication. -/
theorem contains_mul (bits : ℕ) {a b : Interval} {x y : ℝ}
    (hx : a.Contains x) (hy : b.Contains y) : (roundOut bits (a.mul b)).Contains (x * y) :=
  contains_roundOut bits (Interval.contains_mul hx hy)

end Bolza.S33PsiPrecisionRounding

#print axioms Bolza.S33PsiPrecisionRounding.endpoint_bounds
#print axioms Bolza.S33PsiPrecisionRounding.contains_roundOut
#print axioms Bolza.S33PsiPrecisionRounding.width_lt
#print axioms Bolza.S33PsiPrecisionRounding.contains_mul
