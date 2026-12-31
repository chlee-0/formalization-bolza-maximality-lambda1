/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.S33PsiDyadicRounding
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The dyadic real and complex operations used by the S33 coordinate checker. -/

@[expose] public section
set_option autoImplicit false

namespace Bolza.S33PsiRoundedComplex

open S33PsiIntervalArithmetic (Interval)
open S33PsiDyadicRounding (roundOut contains_roundOut scale)

def point (q : ℚ) : Interval :=
  roundOut ⟨q, q⟩

def mul (a b : Interval) : Interval :=
  roundOut (a.mul b)

def square (a : Interval) : Interval :=
  roundOut a.square

def div (a b : Interval) : Interval :=
  mul a (roundOut b.reciprocal)

def sqrtLower (q : ℚ) : ℚ :=
  let n := ((q.num * scale * scale) / (q.den : ℤ)).toNat
  (Nat.sqrt n : ℚ) / (scale : ℚ)

def sqrt (a : Interval) : Interval :=
  let hi := sqrtLower a.hi
  ⟨sqrtLower a.lo, if hi ^ 2 = a.hi then hi else hi + 1 / (scale : ℚ)⟩

/-- The square-root generator is accepted through exact endpoint comparisons. -/
def SqrtChecked (a : Interval) : Prop :=
  0 ≤ a.lo ∧ 0 ≤ (sqrt a).lo ∧ 0 ≤ (sqrt a).hi ∧
    (sqrt a).lo ^ 2 ≤ a.lo ∧ a.hi ≤ (sqrt a).hi ^ 2

theorem contains_point (q : ℚ) : (point q).Contains (q : ℝ) :=
  contains_roundOut (a := ⟨q, q⟩) ⟨le_rfl, le_rfl⟩

theorem contains_mul {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y) :
    (mul a b).Contains (x * y) :=
  contains_roundOut (Interval.contains_mul hx hy)

theorem contains_square {a : Interval} {x : ℝ} (hx : a.Contains x) :
    (square a).Contains (x ^ 2) :=
  contains_roundOut (Interval.contains_square hx)

theorem contains_div {a b : Interval} {x y : ℝ} (hx : a.Contains x) (hy : b.Contains y)
    (hb : 0 < b.lo) : (div a b).Contains (x / y) := by
  have h := contains_mul hx (contains_roundOut (Interval.contains_reciprocal hy hb))
  simpa only [div, div_eq_mul_inv, one_mul] using h

theorem contains_sqrt {a : Interval} {x : ℝ} (hx : a.Contains x) (hc : SqrtChecked a) :
    (sqrt a).Contains (Real.sqrt x) := by
  rcases hc with ⟨ha, hlo, hhi, hl, hu⟩
  exact Interval.contains_sqrt hx ha hlo hhi hl hu

structure ComplexBox where
  re : Interval
  im : Interval

namespace ComplexBox

def Contains (a : ComplexBox) (z : ℂ) : Prop :=
  a.re.Contains z.re ∧ a.im.Contains z.im

def add (a b : ComplexBox) : ComplexBox :=
  ⟨a.re.add b.re, a.im.add b.im⟩

def mul (a b : ComplexBox) : ComplexBox :=
  ⟨(S33PsiRoundedComplex.mul a.re b.re).add (S33PsiRoundedComplex.mul a.im b.im).neg,
    (S33PsiRoundedComplex.mul a.re b.im).add (S33PsiRoundedComplex.mul a.im b.re)⟩

def square (a : ComplexBox) : ComplexBox :=
  ⟨(S33PsiRoundedComplex.square a.re).add (S33PsiRoundedComplex.square a.im).neg,
    S33PsiRoundedComplex.mul (S33PsiRoundedComplex.mul (point 2) a.re) a.im⟩

def scaleBy (a : ComplexBox) (t : Interval) : ComplexBox :=
  ⟨S33PsiRoundedComplex.mul a.re t, S33PsiRoundedComplex.mul a.im t⟩

def conjugate (a : ComplexBox) : ComplexBox :=
  ⟨a.re, a.im.neg⟩

def normSq (a : ComplexBox) : Interval :=
  (S33PsiRoundedComplex.square a.re).add (S33PsiRoundedComplex.square a.im)

def div (a b : ComplexBox) : ComplexBox :=
  let n := a.mul b.conjugate
  ⟨S33PsiRoundedComplex.div n.re b.normSq, S33PsiRoundedComplex.div n.im b.normSq⟩

def rootRadicand (a : ComplexBox) : Interval :=
  S33PsiRoundedComplex.div ((sqrt a.normSq).add a.re) (point 2)

def rootReal (a : ComplexBox) : Interval :=
  sqrt a.rootRadicand

def rootDivisor (a : ComplexBox) : Interval :=
  S33PsiRoundedComplex.mul (point 2) a.rootReal

def root (a : ComplexBox) : ComplexBox :=
  ⟨a.rootReal, S33PsiRoundedComplex.div a.im a.rootDivisor⟩

def RootChecked (a : ComplexBox) : Prop :=
  0 < a.re.lo ∧ SqrtChecked a.normSq ∧ SqrtChecked a.rootRadicand ∧ 0 < a.rootDivisor.lo

theorem contains_add {a b : ComplexBox} {z w : ℂ} (hz : a.Contains z) (hw : b.Contains w) :
    (a.add b).Contains (z + w) := by
  exact ⟨Interval.contains_add hz.1 hw.1, Interval.contains_add hz.2 hw.2⟩

theorem contains_mul {a b : ComplexBox} {z w : ℂ} (hz : a.Contains z) (hw : b.Contains w) :
    (a.mul b).Contains (z * w) := by
  refine ⟨?_, ?_⟩
  · simpa only [mul, Complex.mul_re, sub_eq_add_neg] using Interval.contains_add
      (S33PsiRoundedComplex.contains_mul hz.1 hw.1)
      (Interval.contains_neg (S33PsiRoundedComplex.contains_mul hz.2 hw.2))
  · rw [Complex.mul_im]
    exact Interval.contains_add (S33PsiRoundedComplex.contains_mul hz.1 hw.2)
      (S33PsiRoundedComplex.contains_mul hz.2 hw.1)

theorem contains_square {a : ComplexBox} {z : ℂ} (hz : a.Contains z) :
    a.square.Contains (z ^ 2) := by
  have h₁ := Interval.contains_add (S33PsiRoundedComplex.contains_square hz.1)
    (Interval.contains_neg (S33PsiRoundedComplex.contains_square hz.2))
  have h₂ := S33PsiRoundedComplex.contains_mul
    (S33PsiRoundedComplex.contains_mul (contains_point 2) hz.1) hz.2
  have hre : (z ^ 2).re = z.re ^ 2 + -(z.im ^ 2) := by
    rw [pow_two, Complex.mul_re]
    ring
  have him : (z ^ 2).im = ((2 : ℚ) : ℝ) * z.re * z.im := by
    rw [pow_two, Complex.mul_im]
    push_cast
    ring
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact h₁
  · rw [him]
    exact h₂

theorem contains_scaleBy {a : ComplexBox} {t : Interval} {z : ℂ} {x : ℝ}
    (hz : a.Contains z) (hx : t.Contains x) : (a.scaleBy t).Contains (z * (x : ℂ)) := by
  refine ⟨?_, ?_⟩
  · simpa only [scaleBy, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      using S33PsiRoundedComplex.contains_mul hz.1 hx
  · simpa only [scaleBy, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
      using S33PsiRoundedComplex.contains_mul hz.2 hx

open scoped ComplexConjugate in
theorem contains_conj {a : ComplexBox} {z : ℂ} (hz : a.Contains z) :
    a.conjugate.Contains (conj z) := by
  refine ⟨?_, ?_⟩
  · rw [Complex.conj_re]
    exact hz.1
  · rw [Complex.conj_im]
    exact Interval.contains_neg hz.2

theorem contains_normSq {a : ComplexBox} {z : ℂ} (hz : a.Contains z) :
    a.normSq.Contains (Complex.normSq z) := by
  rw [Complex.normSq_apply, ← pow_two, ← pow_two]
  exact Interval.contains_add (S33PsiRoundedComplex.contains_square hz.1)
    (S33PsiRoundedComplex.contains_square hz.2)

open scoped ComplexConjugate in
theorem contains_div {a b : ComplexBox} {z w : ℂ} (hz : a.Contains z) (hw : b.Contains w)
    (hb : 0 < b.normSq.lo) : (a.div b).Contains (z / w) := by
  have h := contains_mul hz (contains_conj hw)
  have hNorm := contains_normSq hw
  have hre : (z / w).re = (z * conj w).re / Complex.normSq w := by
    rw [Complex.div_re, ← add_div, Complex.mul_re, Complex.conj_re, Complex.conj_im] <;> ring
  have him : (z / w).im = (z * conj w).im / Complex.normSq w := by
    rw [Complex.div_im, ← sub_div, Complex.mul_im, Complex.conj_re, Complex.conj_im] <;> ring
  refine ⟨?_, ?_⟩
  · rw [hre]
    exact S33PsiRoundedComplex.contains_div h.1 hNorm hb
  · rw [him]
    exact S33PsiRoundedComplex.contains_div h.2 hNorm hb

/-- This is the positive-real-part root formula used in the coordinate identity. -/
theorem contains_root {a : ComplexBox} {z : ℂ} (hz : a.Contains z) (hc : a.RootChecked) :
    let r := Real.sqrt ((‖z‖ + z.re) / 2)
    a.root.Contains ⟨r, z.im / (2 * r)⟩ := by
  rcases hc with ⟨_, hNorm, hRad, hDen⟩
  have h := contains_sqrt (contains_normSq hz) hNorm
  rw [Complex.normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at h
  have hTwo : (point 2).Contains (2 : ℝ) := by simpa using contains_point (2 : ℚ)
  have hTwoPos : 0 < (point 2).lo := by decide +kernel
  have hR := S33PsiRoundedComplex.contains_div (Interval.contains_add h hz.1) hTwo hTwoPos
  have hReal := contains_sqrt hR hRad
  have hDiv := S33PsiRoundedComplex.contains_mul hTwo hReal
  exact ⟨hReal, S33PsiRoundedComplex.contains_div hz.2 hDiv hDen⟩

end ComplexBox

end Bolza.S33PsiRoundedComplex

#print axioms Bolza.S33PsiRoundedComplex.contains_sqrt
#print axioms Bolza.S33PsiRoundedComplex.ComplexBox.contains_add
#print axioms Bolza.S33PsiRoundedComplex.ComplexBox.contains_mul
#print axioms Bolza.S33PsiRoundedComplex.ComplexBox.contains_square
#print axioms Bolza.S33PsiRoundedComplex.ComplexBox.contains_scaleBy
#print axioms Bolza.S33PsiRoundedComplex.ComplexBox.contains_div
#print axioms Bolza.S33PsiRoundedComplex.ComplexBox.contains_root
