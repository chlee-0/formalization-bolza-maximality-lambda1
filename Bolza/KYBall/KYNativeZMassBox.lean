/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZDiskBox
import Bolza.KYBall.KYNativeZGaussSeriesBox
import Bolza.KYBall.KYNativeZMassColumns
import Bolza.KYBall.KYNativeZMassColumnBox

/-! Rational box calculation for the finite KY mass samples. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassBox

open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point mul square div sqrt SqrtChecked)
open S33PsiDyadicRounding (roundOut)
open KYNativeZDiskBox (lengthBox lengthInput onePlusLength rootInput branchBox diskBox diskDenInput)
open KYNativeZGaussSeriesBox (lowerBox upperBox)
open KYNativeZMassColumnBox (columnBox translatedColumnBox translatedDenominator)
open KYNativeZMassExport (boxes23 boxes11 sampleLo sampleHi)

def scaleBox : Interval := roundOut ⟨3125365948503 / 10 ^ 12, 3125365953051 / 10 ^ 12⟩

def qBox (i : Fin 23) : Interval := roundOut ⟨(boxes23 i).nodeLo, (boxes23 i).nodeHi⟩
def tBox (j : Fin 11) : Interval := roundOut ⟨(boxes11 j).nodeLo, (boxes11 j).nodeHi⟩

def sqrtTwo : Interval := sqrt (point 2)
def chiBox : Interval := sqrtTwo.add (point 1).neg
def upsilonInput : Interval := mul (point 2) chiBox
def upsilonBox : Interval := sqrt upsilonInput

def argBox (Q T : Interval) : ComplexBox := (branchBox Q T).square.square
def minusArgBox (W : ComplexBox) : ComplexBox := ⟨(point 1).add W.re.neg, W.im.neg⟩

def massInputs (Q T C : Interval) : Interval × Prop :=
  let W := argBox Q T
  let H := lowerBox W
  let Z := diskBox Q T C H (upperBox W)
  let x := Z.normSq
  let X := div (mul (point 2) Z.re) ((point 1).add x)
  let Y := div (mul (point 2) Z.im) ((point 1).add x)
  let E := div ((point 1).add x.neg) ((point 1).add x)
  let h := div sqrtTwo (point 2)
  let X' := mul (X.add Y) h
  let Y' := mul (Y.add X.neg) h
  let S := ((columnBox sqrtTwo X Y E).add
    (translatedColumnBox sqrtTwo chiBox upsilonBox X Y E)).add
    (translatedColumnBox sqrtTwo chiBox upsilonBox X' Y' E)
  let m2 := (point 1).add (square T)
  let normInput := (minusArgBox W).normSq
  let den := mul (mul (mul (sqrt m2) (lengthBox Q T)) (onePlusLength Q T))
    (mul (mul (mul C (sqrt normInput)) (square H.normSq)) (square ((point 1).add x.neg)))
  (div (mul (mul (point 64) Q) S) den,
    SqrtChecked (point 2) ∧ SqrtChecked upsilonInput ∧
    SqrtChecked (lengthInput Q T) ∧ 0 < (onePlusLength Q T).lo ∧
    (rootInput T).RootChecked ∧ SqrtChecked (diskDenInput Q T C) ∧
    0 < (sqrt (diskDenInput Q T C)).lo ∧ 0 < H.normSq.lo ∧
    x.hi < 1 ∧ 0 < ((point 1).add x).lo ∧ 0 < (point 2).lo ∧
    0 < (translatedDenominator upsilonBox X).lo ∧ 0 < (translatedDenominator upsilonBox X').lo ∧
    SqrtChecked m2 ∧ SqrtChecked normInput ∧ 0 < den.lo)

def SampleChecked (i : Fin 23) (j : Fin 11) : Prop :=
  let B := massInputs (qBox i) (tBox j) scaleBox
  B.2 ∧ sampleLo i j ≤ B.1.lo ∧ B.1.hi ≤ sampleHi i j

set_option synthInstance.maxSize 256 in
instance (i : Fin 23) (j : Fin 11) : Decidable (SampleChecked i j) := by
  unfold SampleChecked massInputs
  dsimp only
  unfold ComplexBox.RootChecked
  unfold SqrtChecked
  infer_instance

end Bolza.KYBall.KYNativeZMassBox
