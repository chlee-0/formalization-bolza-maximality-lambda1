/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiRoundedComplex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-! Rational midpoint, displacement and intersection operations. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiCenteredFrontierBox

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox)

def midpoint (A : Interval) : ℚ := (A.lo + A.hi) / 2

def centerInput (A : ComplexBox) : ComplexBox :=
  ⟨⟨midpoint A.re, midpoint A.re⟩, ⟨midpoint A.im, midpoint A.im⟩⟩

def centerPoint (A : ComplexBox) : ℂ :=
  ⟨(midpoint A.re : ℝ), (midpoint A.im : ℝ)⟩

def offsetInterval (A : Interval) : Interval :=
  ⟨A.lo - midpoint A, A.hi - midpoint A⟩

def offsetBox (A : ComplexBox) : ComplexBox :=
  ⟨offsetInterval A.re, offsetInterval A.im⟩

theorem centerInput_contains (A : ComplexBox) :
    (centerInput A).Contains (centerPoint A) :=
  ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩

private theorem contains_midpoint {A : Interval} {x : ℝ} (hx : A.Contains x) :
    A.Contains (midpoint A : ℝ) := by
  have h := hx.1.trans hx.2
  simp only [Interval.Contains, midpoint, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  constructor <;> linarith

theorem centerPoint_mem {A : ComplexBox} {z : ℂ} (hz : A.Contains z) :
    A.Contains (centerPoint A) :=
  ⟨contains_midpoint hz.1, contains_midpoint hz.2⟩

private theorem contains_offsetInterval {A : Interval} {x : ℝ} (hx : A.Contains x) :
    (offsetInterval A).Contains (x - (midpoint A : ℝ)) := by
  simpa only [offsetInterval, Interval.Contains, Rat.cast_sub] using
    And.intro (sub_le_sub_right hx.1 (midpoint A : ℝ))
      (sub_le_sub_right hx.2 (midpoint A : ℝ))

theorem contains_offset {A : ComplexBox} {z : ℂ} (hz : A.Contains z) :
    (offsetBox A).Contains (z - centerPoint A) := by
  exact ⟨contains_offsetInterval hz.1, contains_offsetInterval hz.2⟩

def intersectInterval (A B : Interval) : Interval :=
  ⟨max A.lo B.lo, min A.hi B.hi⟩

private theorem contains_intersectInterval {A B : Interval} {x : ℝ}
    (ha : A.Contains x) (hb : B.Contains x) :
    (intersectInterval A B).Contains x := by
  simp only [intersectInterval, Interval.Contains, Rat.cast_max, Rat.cast_min,
    max_le_iff, le_min_iff]
  exact ⟨⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩⟩

def intersect (A B : ComplexBox) : ComplexBox :=
  ⟨intersectInterval A.re B.re, intersectInterval A.im B.im⟩

theorem contains_intersect {A B : ComplexBox} {z : ℂ}
    (ha : A.Contains z) (hb : B.Contains z) : (intersect A B).Contains z := by
  simpa only [intersect, ComplexBox.Contains] using
    And.intro (contains_intersectInterval ha.1 hb.1) (contains_intersectInterval ha.2 hb.2)

end Bolza.S33PsiCenteredFrontierBox
