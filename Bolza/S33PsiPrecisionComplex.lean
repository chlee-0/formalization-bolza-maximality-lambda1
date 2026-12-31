/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiPrecisionRounding
public import Bolza.S33PsiRoundedComplex
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Precision-selectable complex arithmetic on the existing S33 box type. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiPrecisionComplex

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox)
open scoped ComplexConjugate

def point (q : ℚ) : ComplexBox := ⟨⟨q, q⟩, ⟨0, 0⟩⟩

theorem contains_point (q : ℚ) : (point q).Contains ((q : ℝ) : ℂ) := by
  simp [point, ComplexBox.Contains, Interval.Contains]

def negate (a : ComplexBox) : ComplexBox := ⟨a.re.neg, a.im.neg⟩

theorem contains_negate {a : ComplexBox} {w : ℂ} (h : a.Contains w) :
    (negate a).Contains (-w) := by
  exact ⟨by simpa only [negate, Complex.neg_re] using Interval.contains_neg h.1,
    by simpa only [negate, Complex.neg_im] using Interval.contains_neg h.2⟩

def roundOut (bits : ℕ) (a : ComplexBox) : ComplexBox :=
  ⟨S33PsiPrecisionRounding.roundOut bits a.re, S33PsiPrecisionRounding.roundOut bits a.im⟩

theorem contains_roundOut (bits : ℕ) {a : ComplexBox} {w : ℂ} (h : a.Contains w) :
    (roundOut bits a).Contains w :=
  ⟨S33PsiPrecisionRounding.contains_roundOut bits h.1,
    S33PsiPrecisionRounding.contains_roundOut bits h.2⟩

def mul (bits : ℕ) (a b : ComplexBox) : ComplexBox :=
  roundOut bits ⟨(a.re.mul b.re).add (a.im.mul b.im).neg, (a.re.mul b.im).add (a.im.mul b.re)⟩

theorem contains_mul (bits : ℕ) {a b : ComplexBox} {z w : ℂ}
    (hz : a.Contains z) (hw : b.Contains w) : (mul bits a b).Contains (z * w) := by
  unfold mul
  apply contains_roundOut
  constructor
  · rw [Complex.mul_re, sub_eq_add_neg]
    exact Interval.contains_add (Interval.contains_mul hz.1 hw.1)
      (Interval.contains_neg (Interval.contains_mul hz.2 hw.2))
  · rw [Complex.mul_im]
    exact Interval.contains_add (Interval.contains_mul hz.1 hw.2) (Interval.contains_mul hz.2 hw.1)

def square (bits : ℕ) (a : ComplexBox) : ComplexBox :=
  roundOut bits ⟨a.re.square.add a.im.square.neg, ((⟨2, 2⟩ : Interval).mul a.re).mul a.im⟩

theorem contains_square (bits : ℕ) {a : ComplexBox} {w : ℂ} (h : a.Contains w) :
    (square bits a).Contains (w ^ 2) := by
  have hTwo : ((⟨2, 2⟩ : Interval)).Contains (2 : ℝ) := by norm_num [Interval.Contains]
  unfold square
  apply contains_roundOut
  constructor
  · rw [show (w ^ 2).re = w.re ^ 2 + -(w.im ^ 2) by rw [pow_two, Complex.mul_re]; ring]
    exact Interval.contains_add (Interval.contains_square h.1) (Interval.contains_neg
      (Interval.contains_square h.2))
  · rw [show (w ^ 2).im = 2 * w.re * w.im by rw [pow_two, Complex.mul_im]; ring]
    exact Interval.contains_mul (Interval.contains_mul hTwo h.1) h.2

def normSq (a : ComplexBox) : Interval := a.re.square.add a.im.square

theorem contains_normSq {a : ComplexBox} {w : ℂ} (h : a.Contains w) :
    (normSq a).Contains (Complex.normSq w) := by
  rw [Complex.normSq_apply, ← pow_two, ← pow_two]
  exact Interval.contains_add (Interval.contains_square h.1) (Interval.contains_square h.2)

def divide (bits : ℕ) (a b : ComplexBox) : ComplexBox :=
  let numerator := mul bits a b.conjugate
  let inverse := (normSq b).reciprocal
  roundOut bits ⟨numerator.re.mul inverse, numerator.im.mul inverse⟩

theorem contains_divide (bits : ℕ) {a b : ComplexBox} {z w : ℂ}
    (hz : a.Contains z) (hw : b.Contains w) (hB : 0 < (normSq b).lo) :
    (divide bits a b).Contains (z / w) := by
  have h := contains_mul bits hz (ComplexBox.contains_conj hw)
  have hInv := Interval.contains_reciprocal (contains_normSq hw) hB
  have hRe : (z / w).re = (z * conj w).re * (1 / Complex.normSq w) := by
    rw [Complex.div_re, ← add_div, Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring
  have hIm : (z / w).im = (z * conj w).im * (1 / Complex.normSq w) := by
    rw [Complex.div_im, ← sub_div, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
  unfold divide
  apply contains_roundOut
  constructor
  · rw [hRe]
    exact Interval.contains_mul h.1 hInv
  · rw [hIm]
    exact Interval.contains_mul h.2 hInv

end Bolza.S33PsiPrecisionComplex

#print axioms Bolza.S33PsiPrecisionComplex.contains_mul
#print axioms Bolza.S33PsiPrecisionComplex.contains_square
#print axioms Bolza.S33PsiPrecisionComplex.contains_divide
