/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassRealGeometry
import Bolza.KYBall.KYNativeZPolynomialBox

/-! Box evaluation of one real trial column and its translated Klein
coordinates. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassColumnBox

open ThinPartFermi (Plane)
open PaperSkeleton.SurfaceTheta.DoubleTrial.KleinDensity (d)
open OctagonTrialColumns (upsilon swapZX swapDenominator swapDenominator_pos trialZ)
open KleinOctagonSquare (chi)
open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (point mul square div)
open KYNativeZMassRealGeometry (trial_square)

def columnBox (S X Y E : Interval) : Interval :=
  let A := square X
  let B := square Y
  let N := A.add B
  let U := mul S N
  let V := (square N).add (mul (point 8) (mul A B)).neg
  let W := mul (square V) (point (1 / 4))
  mul (mul (square E) E) (square (KYNativeZPolynomialBox.polynomialBox U W))

theorem column_contains {S X Y E : Interval} {p : Plane} {e : ℝ}
    (hs : S.Contains (Real.sqrt 2)) (hx : X.Contains p.1) (hy : Y.Contains p.2)
    (he : E.Contains e) (he₀ : 0 ≤ e) (hd : d p = e ^ 2) :
    (columnBox S X Y E).Contains (trialZ p ^ 2) := by
  have hSquare := trial_square p he₀ hd
  let n : ℝ := p.1 ^ 2 + p.2 ^ 2
  let A : ℝ := n ^ 2 - 8 * p.1 ^ 2 * p.2 ^ 2
  have hX := S33PsiRoundedComplex.contains_square hx
  have hY := S33PsiRoundedComplex.contains_square hy
  have hn := Interval.contains_add hX hY
  have hS := S33PsiRoundedComplex.contains_mul hs hn
  have hA : ((square ((square X).add (square Y))).add
      (mul (point 8) (mul (square X) (square Y))).neg).Contains A := by
    have h := Interval.contains_add (S33PsiRoundedComplex.contains_square hn)
      (Interval.contains_neg (S33PsiRoundedComplex.contains_mul
        (S33PsiRoundedComplex.contains_point 8) (S33PsiRoundedComplex.contains_mul hX hY)))
    convert h using 1
    simp only [A, n, Rat.cast_ofNat]
    ring
  have hW : (mul (square ((square ((square X).add (square Y))).add
      (mul (point 8) (mul (square X) (square Y))).neg)) (point (1 / 4))).Contains (A ^ 2 / 4) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, ← div_eq_mul_one_div] using
      S33PsiRoundedComplex.contains_mul (S33PsiRoundedComplex.contains_square hA)
        (S33PsiRoundedComplex.contains_point (1 / 4))
  have hPoly := KYNativeZPolynomialBox.polynomial_contains hS hW
  have h := S33PsiRoundedComplex.contains_mul
    (S33PsiRoundedComplex.contains_mul (S33PsiRoundedComplex.contains_square he) he)
    (S33PsiRoundedComplex.contains_square hPoly)
  change trialZ p ^ 2 = e ^ 3 * OctagonResidualTrial.polynomial
    (Real.sqrt 2 * n) (A ^ 2 / 4) ^ 2 at hSquare
  rw [hSquare]
  simpa only [columnBox, pow_succ e 2] using h

def translatedDenominator (V X : Interval) : Interval :=
  (point 1).add (mul V X).neg

def translatedColumnBox (S C V X Y E : Interval) : Interval :=
  let N := translatedDenominator V X
  columnBox S (div (V.add X.neg) N) (div (mul C Y) N) (div (mul C E) N)

theorem translated_column_contains {S C V X Y E : Interval} {p : Plane} {e : ℝ}
    (hs : S.Contains (Real.sqrt 2)) (hc : C.Contains chi) (hv : V.Contains upsilon)
    (hx : X.Contains p.1) (hy : Y.Contains p.2) (he : E.Contains e)
    (he₀ : 0 ≤ e) (hp : 0 < d p) (hDefect : d p = e ^ 2)
    (hn : 0 < (translatedDenominator V X).lo) :
    (translatedColumnBox S C V X Y E).Contains (trialZ (swapZX p) ^ 2) := by
  have hDen : (translatedDenominator V X).Contains (swapDenominator p) := by
    simpa only [translatedDenominator, swapDenominator, sub_eq_add_neg, Rat.cast_one] using
      Interval.contains_add (S33PsiRoundedComplex.contains_point 1)
        (Interval.contains_neg (S33PsiRoundedComplex.contains_mul hv hx))
  have hX := S33PsiRoundedComplex.contains_div (Interval.contains_add hv (Interval.contains_neg hx)) hDen hn
  have hY := S33PsiRoundedComplex.contains_div (S33PsiRoundedComplex.contains_mul hc hy) hDen hn
  have hE := S33PsiRoundedComplex.contains_div (S33PsiRoundedComplex.contains_mul hc he) hDen hn
  have hχ : 0 ≤ chi := by
    unfold chi
    exact sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by norm_num))
  have he' : 0 ≤ chi * e / swapDenominator p :=
    div_nonneg (mul_nonneg hχ he₀) (swapDenominator_pos hp).le
  exact column_contains hs (by simpa only [swapZX, sub_eq_add_neg] using hX) hY hE he'
    (KYNativeZMassRealGeometry.translated_defect p hp hDefect)

end Bolza.KYBall.KYNativeZMassColumnBox

#print axioms Bolza.KYBall.KYNativeZMassColumnBox.column_contains
#print axioms Bolza.KYBall.KYNativeZMassColumnBox.translated_column_contains
