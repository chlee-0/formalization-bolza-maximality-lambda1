/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Points
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
The side of the octahedral face from the octagon centre to a side midpoint
lies on the imaginary axis. Its hyperbolic midpoint is at height `sqrt u`,
where the existing octagon side midpoint has height `u`.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometryBase

open scoped UpperHalfPlane MatrixGroups
open Matrix.SpecialLinearGroup
open Bolza.R2AOctagonGenerators.MatrixBase
open Bolza.R2EOctagonBelyiSide.Points (one_lt_u vertical)
open ThinPartUniformizingAction (nativeSL2 nativeSL2_neg_one)

def edgeHeight : ℝ := Real.sqrt u

def inverseEdgeHeight : ℝ := Real.sqrt uInv

theorem one_lt_edgeHeight : 1 < edgeHeight := by
  unfold edgeHeight
  exact Real.lt_sqrt_of_sq_lt (by simpa using one_lt_u)

theorem edgeHeight_pos : 0 < edgeHeight := zero_lt_one.trans one_lt_edgeHeight

theorem inverseEdgeHeight_pos : 0 < inverseEdgeHeight := by
  unfold inverseEdgeHeight
  rw [uInv_eq_inv]
  exact Real.sqrt_pos.2 (inv_pos.2 (zero_lt_one.trans one_lt_u))

theorem edgeHeight_sq : edgeHeight ^ 2 = u :=
  Real.sq_sqrt (zero_lt_one.trans one_lt_u).le

theorem inverseEdgeHeight_sq : inverseEdgeHeight ^ 2 = uInv := by
  unfold inverseEdgeHeight
  rw [uInv_eq_inv]
  exact Real.sq_sqrt (inv_pos.2 (zero_lt_one.trans one_lt_u)).le

theorem edgeHeight_mul_inverse : edgeHeight * inverseEdgeHeight = 1 := by
  unfold edgeHeight inverseEdgeHeight
  rw [← Real.sqrt_mul (zero_lt_one.trans one_lt_u).le, u_mul_uInv, Real.sqrt_one]

/-- The order-two vertex of the finer chamber in the actual octagon coordinates. -/
def edgeMidpoint : ℍ := vertical edgeHeight edgeHeight_pos

/-- A lift of the half-turn about the order-two vertex. -/
def edgeHalfTurn : SL(2, ℝ) :=
  ⟨!![0, -edgeHeight; inverseEdgeHeight, 0], by
    rw [Matrix.det_fin_two_of, mul_zero, neg_mul, zero_sub, neg_neg,
      edgeHeight_mul_inverse]⟩

@[simp] theorem coe_edgeHalfTurn :
    (edgeHalfTurn : Matrix (Fin 2) (Fin 2) ℝ) =
      !![0, -edgeHeight; inverseEdgeHeight, 0] := rfl

theorem edgeHalfTurn_sq : edgeHalfTurn ^ 2 = (-1 : SL(2, ℝ)) := by
  apply Subtype.ext
  simp only [pow_two, coe_mul, coe_edgeHalfTurn, coe_neg, coe_one,
    Matrix.one_fin_two, Matrix.mul_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [edgeHeight_mul_inverse,
    mul_comm inverseEdgeHeight edgeHeight]

/-- The actual actions on the arithmetic octagon's covering plane. -/
def edgeMotion : ℍ ≃ᵢ ℍ := nativeSL2 edgeHalfTurn

def faceMotion : ℍ ≃ᵢ ℍ := nativeSL2 (edgeHalfTurn * R)

theorem faceMotion_eq : faceMotion = edgeMotion * Bolza.R2EOctagonBelyiSide.Action.rotation :=
  map_mul nativeSL2 _ _

theorem edgeMotion_sq : edgeMotion ^ 2 = 1 := by
  rw [edgeMotion, ← map_pow, edgeHalfTurn_sq, nativeSL2_neg_one]

theorem sin_theta_pos : 0 < Real.sin theta :=
  Real.sin_pos_of_pos_of_lt_pi (by unfold theta; linarith [Real.pi_pos])
    (by unfold theta; linarith [Real.pi_pos])

private theorem sin_theta_sq : Real.sin theta ^ 2 = (2 - Real.sqrt 2) / 4 := by
  have ht : Real.sqrt 2 < 2 := by
    nlinarith [BolzaQuaternionOrder.sqrt2_mul, Real.sqrt_nonneg 2]
  rw [theta, Real.sin_pi_div_eight, div_pow, Real.sq_sqrt (by linarith)]
  norm_num

theorem height_sum_mul_sin : (edgeHeight + inverseEdgeHeight) * Real.sin theta = 1 := by
  have hua : u + uInv = 2 * a := by unfold u uInv; ring
  have hh : (edgeHeight + inverseEdgeHeight) ^ 2 = 2 * a + 2 := by
    linear_combination edgeHeight_sq + inverseEdgeHeight_sq + 2 * edgeHeight_mul_inverse + hua
  have hs : ((edgeHeight + inverseEdgeHeight) * Real.sin theta) ^ 2 = (1 : ℝ) ^ 2 := by
    rw [mul_pow, hh, sin_theta_sq, a]
    linear_combination -(1 / 2 : ℝ) * BolzaQuaternionOrder.sqrt2_mul
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_right ?_
  have hp := mul_pos (add_pos edgeHeight_pos inverseEdgeHeight_pos) sin_theta_pos
  linarith

end Bolza.SpectralTrace.BolzaTriangleGeometryBase
