/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZGaussSeriesBox

/-! Seven-term enclosures with an outward-rounded error for either
ellipse and its reflected partner. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseSeriesBox

open Polynomial
open S33PsiRoundedComplex (ComplexBox)
open S33PsiDyadicRounding (roundOut contains_roundOut)
open KYNativeZSeriesBox (hornerBox widen horner_contains widen_contains)
open KYNativeZSeriesCoefficients (lower upper lower_eq upper_eq)
open KYNativeZComplexEulerTail (remainder_le)
open KYInverseSchwarzRows (lowerEuler upperEuler)
open private lowerTerms upperTerms lower_sum upper_sum from Bolza.KYBall.KYNativeZGaussSeriesBox

private def error (a r : ℚ) : ℚ :=
  let tail := a * r ^ 7 / (1 - r)
  (roundOut ⟨tail, tail⟩).hi

private theorem error_le (a r : ℚ) :
    (a : ℝ) * (r : ℝ) ^ 7 / (1 - (r : ℝ)) ≤ (error a r : ℝ) := by
  let tail := a * r ^ 7 / (1 - r)
  have h := (contains_roundOut
    (a := ⟨tail, tail⟩) (x := (tail : ℝ)) ⟨le_rfl, le_rfl⟩).2
  simpa only [error, tail, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_sub, Rat.cast_one]
    using h

def lowerBox (W : ComplexBox) (r : ℚ) : ComplexBox :=
  widen (hornerBox W lowerTerms) (error (lower 7) r)

def upperBox (W : ComplexBox) (r : ℚ) : ComplexBox :=
  widen (hornerBox W upperTerms) (error (upper 7) r)

theorem lower_contains {W : ComplexBox} {w : ℂ} {r : ℚ} (hw : W.Contains w)
    (hRadius : ‖w‖ ≤ (r : ℝ)) (hr : (r : ℝ) < 1) :
    (lowerBox W r).Contains (lowerEuler w) := by
  apply widen_contains (horner_contains hw lowerTerms)
  rw [lower_sum, lowerEuler]
  refine (remainder_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 7 hRadius hr).trans ?_
  have hCoeff : ordinaryHypergeometricCoefficient (1 / 8 : ℝ) (1 / 4) (7 / 8) 7 =
      (lower 7 : ℝ) := (lower_eq (7 : Fin 8)).symm
  rw [hCoeff]
  exact error_le (lower 7) r

theorem upper_contains {W : ComplexBox} {w : ℂ} {r : ℚ} (hw : W.Contains w)
    (hRadius : ‖w‖ ≤ (r : ℝ)) (hr : (r : ℝ) < 1) :
    (upperBox W r).Contains (upperEuler w) := by
  apply widen_contains (horner_contains hw upperTerms)
  rw [upper_sum, upperEuler]
  refine (remainder_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 7 hRadius hr).trans ?_
  have hCoeff : ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 8) (9 / 8) 7 =
      (upper 7 : ℝ) := (upper_eq (7 : Fin 8)).symm
  rw [hCoeff]
  exact error_le (upper 7) r

end Bolza.KYBall.KYNativeZEllipseSeriesBox

#print axioms Bolza.KYBall.KYNativeZEllipseSeriesBox.lower_contains
#print axioms Bolza.KYBall.KYNativeZEllipseSeriesBox.upper_contains
