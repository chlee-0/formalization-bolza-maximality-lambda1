/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZMassComplex

/-! Complex extensions of the four KY node integrands involving trial derivatives.
At a point `(q, t)`, the arguments are `z = diskC C q t`, `w = diskC C q (-t)`,
`b = branchC q t`, `bs = branchC q (-t)`, `J = densityC C q t`,
`f = fieldFactor C q t`, and `fs = fieldFactor C q (-t)`. The suffix `s` marks evaluation at `(q, -t)`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeRows

open Complex
open scoped BigOperators
open OctagonResidualTrial (coefficients)
open KYNativeZEllipseDisk (root)
open KYNativeZMassComplex (turnPartner)
open KYNativeZMassComplexTrial (radial klein angle polynomialC squareTrial)
open private translate turn from Bolza.KYBall.KYNativeZMassSum

/-- The integer table of `polynomialC`, without the side factor. -/
def tableC (s w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range (27 - 4 * j),
    (((coefficients[j]?.getD #[])[i]?.getD 0 : ℤ) : ℂ) * (s - 3 / 5) ^ i * w ^ j

/-- Its partial derivative in `s`. -/
def tableS (s w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range (27 - 4 * j),
    (((coefficients[j]?.getD #[])[i]?.getD 0 : ℤ) : ℂ) * ((i : ℂ) * (s - 3 / 5) ^ (i - 1)) * w ^ j

/-- Its partial derivative in `w`. -/
def tableW (s w : ℂ) : ℂ :=
  ∑ j ∈ Finset.range 7, ∑ i ∈ Finset.range (27 - 4 * j),
    (((coefficients[j]?.getD #[])[i]?.getD 0 : ℤ) : ℂ) * (s - 3 / 5) ^ i * ((j : ℂ) * w ^ (j - 1))

/-- The partial derivative of `polynomialC` in `s`. -/
def polynomialS (s w : ℂ) : ℂ :=
  (((1 - s) * (2 - s) ^ 2 + w) * tableS s w - (2 - s) * (4 - 3 * s) * tableC s w) / 4000000000

/-- The partial derivative of `polynomialC` in `w`. -/
def polynomialW (s w : ℂ) : ℂ :=
  (((1 - s) * (2 - s) ^ 2 + w) * tableW s w + tableC s w) / 4000000000

/-- The first argument of `polynomialC` in `squareTrial`. -/
def sideC (x y : ℂ) : ℂ := (Real.sqrt 2 : ℂ) * (1 - radial x y ^ 2)

/-- The factor `P` with `squareTrial x y = radial x y ^ 3 * P ^ 2`. -/
def trialPoly (x y : ℂ) : ℂ := polynomialC (sideC x y) (angle x y ^ 2 / 4)

/-- `(1 - x * y) * ∂/∂x (radial ^ (3/2) * P) = root radial * trialDeriv`. There is no root in this function. -/
def trialDeriv (x y : ℂ) : ℂ :=
  let r := radial x y
  let a := 2 * (Real.sqrt 2 : ℂ) * r ^ 2 * polynomialS (sideC x y) (angle x y ^ 2 / 4) - 3 / 2 * trialPoly x y
  let b := r ^ 2 * angle x y * polynomialW (sideC x y) (angle x y ^ 2 / 4) / 2
  klein y x * (r * a - 4 * angle x y * b / (1 + r)) + 4 * b * klein x y ^ 3

/-- One trial column: its two disk arguments and its coframe phase with the partner phase. -/
structure Column where
  x : ℂ
  y : ℂ
  phase : ℂ
  phases : ℂ

namespace Column

def deriv (c : Column) : ℂ := c.phase * trialDeriv c.x c.y
def derivs (c : Column) : ℂ := c.phases * trialDeriv c.y c.x

/-- The coframe derivative of `squareTrial`, and its partner. -/
def square (c : Column) : ℂ := 2 * radial c.x c.y ^ 2 * trialPoly c.x c.y * c.deriv
def squares (c : Column) : ℂ := 2 * radial c.x c.y ^ 2 * trialPoly c.x c.y * c.derivs

/-- The coframe derivative of the trial column, and its partner. Only these two need `0 < (radial x y).re`. -/
def value (c : Column) : ℂ := root (radial c.x c.y) * c.deriv
def values (c : Column) : ℂ := root (radial c.x c.y) * c.derivs

/-- The gradient product of the column. The phases cancel. -/
def gradient (c : Column) : ℂ := radial c.x c.y * trialDeriv c.x c.y * trialDeriv c.y c.x

end Column

/-- The translation constant of `translate`. -/
def shiftV : ℂ := ((Real.sqrt (Real.sqrt 2 - 1) : ℝ) : ℂ)

/-- The quotient `(1 - v * y) / (1 - v * x)`: the phase of `translate` at `x` with partner `y`. -/
def translatePhase (x y : ℂ) : ℂ := (1 - shiftV * y) / (1 - shiftV * x)

def columnX (z w : ℂ) : Column := ⟨translate z, translate w, translatePhase z w, translatePhase w z⟩

def columnY (z w : ℂ) : Column :=
  ⟨translate (turn z), translate (turnPartner w), turn 1 * translatePhase (turn z) (turnPartner w),
    turnPartner 1 * translatePhase (turnPartner w) (turn z)⟩

def columnZ (z w : ℂ) : Column := ⟨z, w, 1, 1⟩

/-- The sum of the three paired field squares, as in `n2C`. -/
def fieldSquare (b bs f fs : ℂ) : ℂ := 2 * f * fs * (1 + b * bs) ^ 2

def sgC (J z w b bs f fs : ℂ) : ℂ :=
  J * fieldSquare b bs f fs * ((columnX z w).gradient + (columnY z w).gradient + (columnZ z w).gradient)

def ru2C (J z w : ℂ) : ℂ :=
  let X := columnX z w
  let Y := columnY z w
  let Z := columnZ z w
  J * ((Y.square - Z.square) * (Y.squares - Z.squares) + (Z.square - X.square) * (Z.squares - X.squares) +
    (X.square - Y.square) * (X.squares - Y.squares)) / 3

/-- The three components of the extension of `closedEta` (use `bs`, `fs`). -/
def fieldX (bs fs : ℂ) : ℂ := fs * (bs ^ 2 - 1)
def fieldY (bs fs : ℂ) : ℂ := I * fs * (1 + bs ^ 2)
def fieldZ (bs fs : ℂ) : ℂ := 2 * fs * bs

/-- The three components of the partner (use `b`, `f`). -/
def fieldXs (b f : ℂ) : ℂ := f * (b ^ 2 - 1)
def fieldYs (b f : ℂ) : ℂ := -(I * f * (1 + b ^ 2))
def fieldZs (b f : ℂ) : ℂ := 2 * f * b

def q1C (J z w b bs f fs : ℂ) : ℂ :=
  let X := columnX z w
  let Y := columnY z w
  let Z := columnZ z w
  J * (fieldX bs fs * X.value * (Y.square - Z.square) + fieldXs b f * X.values * (Y.squares - Z.squares) +
    (fieldY bs fs * Y.value * (Z.square - X.square) + fieldYs b f * Y.values * (Z.squares - X.squares)) +
    (fieldZ bs fs * Z.value * (X.square - Y.square) + fieldZs b f * Z.values * (X.squares - Y.squares))) / (-3)

def alphaC (J z w b bs f fs : ℂ) : ℂ :=
  let X := columnX z w
  let Y := columnY z w
  let Z := columnZ z w
  J * (fieldZ bs fs * X.value * Y.value - fieldZs b f * X.values * Y.values +
    (fieldX bs fs * Y.value * Z.value - fieldXs b f * Y.values * Z.values) +
    (fieldY bs fs * Z.value * X.value - fieldYs b f * Z.values * X.values)) / (3 * I)

theorem squareTrial_eq (x y : ℂ) :
    squareTrial x y = radial x y ^ 3 * trialPoly x y ^ 2 := rfl

theorem one_add_radial_ne_zero {x y : ℂ} (h : 1 + x * y ≠ 0) :
    1 + radial x y ≠ 0 := by
  have heq : 1 + radial x y = 2 / (1 + x * y) := by
    unfold radial
    field_simp
    <;> ring
  rw [heq]
  exact div_ne_zero (by norm_num) h

end Bolza.KYBall.KYNativeZDerivativeRows

#print axioms Bolza.KYBall.KYNativeZDerivativeRows.polynomialS
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.polynomialW
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.trialDeriv
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.sgC
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.ru2C
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.q1C
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.alphaC
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.squareTrial_eq
#print axioms Bolza.KYBall.KYNativeZDerivativeRows.one_add_radial_ne_zero
