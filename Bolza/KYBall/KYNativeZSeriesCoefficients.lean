/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYInverseSchwarzRows

/-! Exact rational coefficients for the seven-term Euler evaluation and
the first omitted term. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSeriesCoefficients

open Polynomial

def lower : Fin 8 → ℚ :=
  ![1, 1 / 28, 3 / 224, 153 / 20608, 49725 / 10221568, 143055 / 40886272,
    5865255 / 2196176896, 18662175 / 8784707584]

def upper : Fin 8 → ℚ :=
  ![1, 1 / 12, 55 / 1632, 209 / 10880, 2223 / 174080, 15561 / 1679360,
    95589 / 13434880, 427635 / 75235328]

theorem lower_eq (n : Fin 8) :
    (lower n : ℝ) = ordinaryHypergeometricCoefficient (1 / 8 : ℝ) (1 / 4) (7 / 8) n := by
  fin_cases n <;>
    norm_num [lower, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]

theorem upper_eq (n : Fin 8) :
    (upper n : ℝ) = ordinaryHypergeometricCoefficient (1 / 4 : ℝ) (3 / 8) (9 / 8) n := by
  fin_cases n <;>
    norm_num [upper, ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]

end Bolza.KYBall.KYNativeZSeriesCoefficients

#print axioms Bolza.KYBall.KYNativeZSeriesCoefficients.lower_eq
#print axioms Bolza.KYBall.KYNativeZSeriesCoefficients.upper_eq
