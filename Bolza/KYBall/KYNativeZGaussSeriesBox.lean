/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZComplexEulerTail
import Bolza.KYBall.KYNativeZSeriesCoefficients
import Bolza.KYBall.KYNativeZSeriesBox

/-! Seven-term Euler enclosures with the uniform radius of one grid unit. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZGaussSeriesBox

open Finset Polynomial
open S33PsiRoundedComplex (ComplexBox)
open KYNativeZSeriesBox (horner hornerBox widen widen_contains horner_contains)
open KYNativeZSeriesCoefficients (lower upper lower_eq upper_eq)
open KYInverseSchwarzRows (lowerEuler upperEuler)
open KYNativeZComplexEulerTail (remainder_le)

private def lowerTerms : List ℚ := [lower 0, lower 1, lower 2, lower 3, lower 4, lower 5, lower 6]
private def upperTerms : List ℚ := [upper 0, upper 1, upper 2, upper 3, upper 4, upper 5, upper 6]

def lowerBox (W : ComplexBox) : ComplexBox := widen (hornerBox W lowerTerms) (1 / 2 ^ 32)
def upperBox (W : ComplexBox) : ComplexBox := widen (hornerBox W upperTerms) (1 / 2 ^ 32)

private theorem lower_cast (i : Fin 8) :
    (lower i : ℂ) = ((ordinaryHypergeometricCoefficient (1 / 8 : ℝ) (1 / 4) (7 / 8) i : ℝ) : ℂ) := by
  rw [← Complex.ofReal_ratCast, lower_eq]

private theorem upper_cast (i : Fin 8) :
    (upper i : ℂ) = ((ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 8) (9 / 8) i : ℝ) : ℂ) := by
  rw [← Complex.ofReal_ratCast, upper_eq]

private theorem lower_sum (w : ℂ) :
    horner w lowerTerms = ∑ n ∈ range 7,
      ((ordinaryHypergeometricCoefficient (1 / 8 : ℝ) (1 / 4) (7 / 8) n : ℝ) : ℂ) * w ^ n := by
  simp only [lowerTerms, horner, lower_cast, sum_range_succ, sum_range_zero]
  norm_num
  ring

private theorem upper_sum (w : ℂ) :
    horner w upperTerms = ∑ n ∈ range 7,
      ((ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 8) (9 / 8) n : ℝ) : ℂ) * w ^ n := by
  simp only [upperTerms, horner, upper_cast, sum_range_succ, sum_range_zero]
  norm_num
  ring

theorem lower_contains {W : ComplexBox} {w : ℂ} (hw : W.Contains w)
    (hr : ‖w‖ ≤ (9 / 125 : ℝ)) : (lowerBox W).Contains (lowerEuler w) := by
  apply widen_contains (horner_contains hw lowerTerms)
  rw [lower_sum, lowerEuler]
  refine (remainder_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 7 hr (by norm_num)).trans ?_
  have hc := (lower_eq (7 : Fin 8)).symm
  norm_num [lower] at hc ⊢
  rw [hc]
  norm_num

theorem upper_contains {W : ComplexBox} {w : ℂ} (hw : W.Contains w)
    (hr : ‖w‖ ≤ (9 / 125 : ℝ)) : (upperBox W).Contains (upperEuler w) := by
  apply widen_contains (horner_contains hw upperTerms)
  rw [upper_sum, upperEuler]
  refine (remainder_le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) 7 hr (by norm_num)).trans ?_
  have hc := (upper_eq (7 : Fin 8)).symm
  norm_num [upper] at hc ⊢
  rw [hc]
  norm_num

end Bolza.KYBall.KYNativeZGaussSeriesBox

#print axioms Bolza.KYBall.KYNativeZGaussSeriesBox.lower_contains
#print axioms Bolza.KYBall.KYNativeZGaussSeriesBox.upper_contains
