/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.BranchTrial

noncomputable section

namespace Bolza.KYBall.HarmonicCoordinates

/-- Coefficient of the monomial quadratic differential in the regular sphere coordinate. -/
abbrev q := CurveInversion.q

/-- The KY third numerator has sign opposite to the uncorrected T3 dictionary. -/
def numerator (j : Fin 3) (z : ℂ) : ℂ :=
  ![1 - z ^ 2, Complex.I * (1 + z ^ 2), -2 * z] j

def v (j : Fin 3) (z : ℂ) : ℂ := numerator j z / (z ^ 5 - z)

/-- Round coordinates in the order used in KY. -/
def round (z : ℂ) (j : Fin 3) : ℝ :=
  ![BranchTrial.sphereX z, BranchTrial.sphereY z, BranchTrial.sphereZ z] j

/-- Transition from the reciprocal affine copy to the fixed sphere axes. -/
def chartSign (side : Bool) (j : Fin 3) : ℝ := if side then ![1, -1, -1] j else 1

def delta (i j : Fin 3) : ℝ := if i = j then 1 else 0

theorem v_combinations (z : ℂ) :
    v 0 z = q 0 z - q 2 z ∧
    v 1 z = Complex.I * (q 0 z + q 2 z) ∧ v 2 z = -2 * q 1 z := by
  constructor
  · simp [v, numerator, q, CurveInversion.q, sub_div]
  constructor
  · simp [v, numerator, q, CurveInversion.q, add_div, mul_div_assoc]
  · simp [v, numerator, q, CurveInversion.q, mul_div_assoc, neg_div]

end Bolza.KYBall.HarmonicCoordinates
