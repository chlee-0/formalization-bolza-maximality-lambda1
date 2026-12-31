/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.S33PsiRoundedComplex
import Mathlib.Analysis.Complex.Norm

/-! Complex Horner evaluation in rational boxes with a uniform disk error. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSeriesBox

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point)

/-- The head of the list is the constant coefficient. -/
def horner (z : ℂ) : List ℚ → ℂ
  | [] => 0
  | a :: tail => (a : ℂ) + z * horner z tail

def realBox (a : Interval) : ComplexBox :=
  ⟨a, point 0⟩

def hornerBox (z : ComplexBox) : List ℚ → ComplexBox
  | [] => realBox (point 0)
  | a :: tail => (realBox (point a)).add (z.mul (hornerBox z tail))

private theorem contains_realBox {a : Interval} {x : ℝ} (hx : a.Contains x) :
    (realBox a).Contains (x : ℂ) := by
  exact ⟨hx, by simpa only [realBox, Complex.ofReal_im, Rat.cast_zero] using
    S33PsiRoundedComplex.contains_point 0⟩

theorem horner_contains {z : ℂ} {Z : ComplexBox} (hz : Z.Contains z) (coefficients : List ℚ) :
    (hornerBox Z coefficients).Contains (horner z coefficients) := by
  induction coefficients with
  | nil =>
      have h := contains_realBox (S33PsiRoundedComplex.contains_point 0)
      simpa only [horner, hornerBox, Rat.cast_zero, Complex.ofReal_zero] using h
  | cons a tail ih =>
      have h := contains_realBox (S33PsiRoundedComplex.contains_point a)
      exact ComplexBox.contains_add h (ComplexBox.contains_mul hz ih)

def widen (Z : ComplexBox) (r : ℚ) : ComplexBox :=
  Z.add ⟨⟨-r, r⟩, ⟨-r, r⟩⟩

/-- An error bounded in the complex norm fits both real coordinate intervals. -/
theorem widen_contains {Z : ComplexBox} {z w : ℂ} {r : ℚ}
    (hz : Z.Contains z) (he : ‖w - z‖ ≤ (r : ℝ)) : (widen Z r).Contains w := by
  have hRe := abs_le.mp ((Complex.abs_re_le_norm (w - z)).trans he)
  have hIm := abs_le.mp ((Complex.abs_im_le_norm (w - z)).trans he)
  have hBox : (⟨⟨-r, r⟩, ⟨-r, r⟩⟩ : ComplexBox).Contains (w - z) := by
    exact ⟨by simpa only [Interval.Contains, Rat.cast_neg] using hRe,
      by simpa only [Interval.Contains, Rat.cast_neg] using hIm⟩
  have h := ComplexBox.contains_add hz hBox
  rw [show z + (w - z) = w by rw [add_comm z, sub_add_cancel]] at h
  exact h

end Bolza.KYBall.KYNativeZSeriesBox

#print axioms Bolza.KYBall.KYNativeZSeriesBox.horner_contains
#print axioms Bolza.KYBall.KYNativeZSeriesBox.widen_contains
