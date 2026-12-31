/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZGaussGeometry
import Bolza.KYBall.KYNativeZSeriesBox

/-! The disk enclosure follows the literal marked disk formula. The only
principal root is taken at `1 + it`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDiskBox

open Complex
open KYNativeZChart (branch branch_eq disk length)
open KYInverseSchwarzRows (lowerEuler upperEuler)
open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point mul square div sqrt SqrtChecked)
open KYNativeZSeriesBox (realBox)
open scoped ComplexConjugate

def lengthInput (Q T : Interval) : Interval :=
  (point 1).add (mul (square (square Q)) ((point 1).add (square T)))

def lengthBox (Q T : Interval) : Interval := sqrt (lengthInput Q T)

def onePlusLength (Q T : Interval) : Interval := (point 1).add (lengthBox Q T)

def rootInput (T : Interval) : ComplexBox := ⟨point 1, T⟩

def branchBox (Q T : Interval) : ComplexBox :=
  (rootInput T).scaleBy (div (square Q) (onePlusLength Q T))

def diskDenInput (Q T C : Interval) : Interval := mul C (onePlusLength Q T)

def diskBox (Q T C : Interval) (H U : ComplexBox) : ComplexBox :=
  (((rootInput T).root.scaleBy Q).scaleBy
    (div (point 1) (sqrt (diskDenInput Q T C)))).mul (U.div H)

private theorem point_one : (point 1).Contains (1 : ℝ) := by
  simpa only [Rat.cast_one] using S33PsiRoundedComplex.contains_point 1

theorem length_contains {Q T : Interval} {q t : ℝ}
    (hq : Q.Contains q) (ht : T.Contains t) (hc : SqrtChecked (lengthInput Q T)) :
    (lengthBox Q T).Contains (length q t) := by
  have hq₄ := S33PsiRoundedComplex.contains_square (S33PsiRoundedComplex.contains_square hq)
  have ht₂ := S33PsiRoundedComplex.contains_square ht
  have h := Interval.contains_add point_one (S33PsiRoundedComplex.contains_mul hq₄
    (Interval.contains_add point_one ht₂))
  have hpow : (q ^ 2) ^ 2 = q ^ 4 := by ring
  simpa only [hpow, lengthBox, lengthInput, length] using S33PsiRoundedComplex.contains_sqrt h hc

private theorem rootInput_contains {T : Interval} {t : ℝ} (ht : T.Contains t) :
    (rootInput T).Contains (1 + I * (t : ℂ)) := by
  refine ⟨?_, ?_⟩
  · simpa only [rootInput, add_re, one_re, mul_re, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, one_mul, sub_zero, add_zero] using point_one
  · simpa only [rootInput, add_im, one_im, mul_im, I_re, I_im, ofReal_re, ofReal_im,
      zero_mul, one_mul, zero_add] using ht

theorem branch_contains {Q T : Interval} {q t : ℝ}
    (hq : Q.Contains q) (ht : T.Contains t) (hl : SqrtChecked (lengthInput Q T))
    (hd : 0 < (onePlusLength Q T).lo) : (branchBox Q T).Contains (branch q t) := by
  have hlen := Interval.contains_add point_one (length_contains hq ht hl)
  have hk := S33PsiRoundedComplex.contains_div (S33PsiRoundedComplex.contains_square hq) hlen hd
  have hz := ComplexBox.contains_scaleBy (rootInput_contains ht) hk
  rw [branch_eq, mul_comm]
  exact hz

theorem disk_contains {Q T C : Interval} {H U : ComplexBox} {q t c : ℝ}
    (hq : Q.Contains q) (ht : T.Contains t) (hc : C.Contains c)
    (hh : H.Contains (lowerEuler (branch q t ^ 4))) (hu : U.Contains (upperEuler (branch q t ^ 4)))
    (hl : SqrtChecked (lengthInput Q T)) (hr : (rootInput T).RootChecked)
    (hd : SqrtChecked (diskDenInput Q T C)) (hDen : 0 < (sqrt (diskDenInput Q T C)).lo)
    (hH : 0 < H.normSq.lo) :
    (diskBox Q T C H U).Contains (disk c q t) := by
  have hroot := KYNativeZGaussGeometry.root_contains (rootInput_contains ht) hr
  have hnum := ComplexBox.contains_scaleBy hroot hq
  have hlen := Interval.contains_add point_one (length_contains hq ht hl)
  have hden := S33PsiRoundedComplex.contains_sqrt (S33PsiRoundedComplex.contains_mul hc hlen) hd
  have hinv := S33PsiRoundedComplex.contains_div point_one hden hDen
  have h := ComplexBox.contains_mul (ComplexBox.contains_scaleBy hnum hinv)
    (ComplexBox.contains_div hu hh hH)
  simpa only [diskBox, diskDenInput, onePlusLength, disk, Rat.cast_one, Complex.ofReal_div, Complex.ofReal_one, ← div_eq_mul_one_div,
    mul_comm (((1 + I * (t : ℂ)) ^ (2⁻¹ : ℂ)))] using h

end Bolza.KYBall.KYNativeZDiskBox

#print axioms Bolza.KYBall.KYNativeZDiskBox.length_contains
#print axioms Bolza.KYBall.KYNativeZDiskBox.branch_contains
#print axioms Bolza.KYBall.KYNativeZDiskBox.disk_contains
