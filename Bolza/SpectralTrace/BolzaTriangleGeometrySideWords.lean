/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryBase
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Exact conjugation on the four prescribed octagon side pairings. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BolzaTriangleGeometrySideWords

open scoped MatrixGroups
open Matrix.SpecialLinearGroup
open Bolza.BolzaQuaternionOrder
open Bolza.R2AOctagonGenerators.MatrixBase
open Bolza.SpectralTrace.BolzaTriangleGeometryBase

local notation "S₀" => toSL g0 g0_norm
local notation "S₁" => toSL g1 g1_norm
local notation "S₂" => toSL g2 g2_norm
local notation "S₃" => toSL g3 g3_norm
local notation "t" => Real.sqrt 2

private theorem coe_side_zero :
    (S₀ : Matrix (Fin 2) (Fin 2) ℝ) = !![u, 0; 0, uInv] := by
  change iotaM g0 = _
  simp only [iotaM, g0, mat, map_add, map_one, map_zero, embR_rt, a, u, uInv]
  apply matrix_eq_of_entries <;> ring

private theorem coe_side_one :
    (S₁ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a + b * t / 2, b * t / 2; b * t / 2, a - b * t / 2] := by
  change iotaM g1 = _
  simp only [iotaM, g1, mat, map_add, map_one, map_zero, embR_rt, a]
  apply matrix_eq_of_entries <;> ring

private theorem coe_side_two :
    (S₂ : Matrix (Fin 2) (Fin 2) ℝ) = !![a, b; b, a] := by
  change iotaM g2 = _
  simp only [iotaM, g2, mat, map_add, map_one, map_zero, map_neg, embR_rt, a]
  apply matrix_eq_of_entries
  · linear_combination (b / 2) * sqrt2_mul
  · linear_combination (b / 2) * sqrt2_mul
  · linear_combination (b / 2) * sqrt2_mul
  · linear_combination (-b / 2) * sqrt2_mul

private theorem coe_side_three :
    (S₃ : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a - b * t / 2, b * t / 2; b * t / 2, a + b * t / 2] := by
  change iotaM g3 = _
  simp only [iotaM, g3, mat, map_add, map_one, map_zero, map_neg, embR_rt, a]
  apply matrix_eq_of_entries <;> ring

private theorem coe_conjugate {M : SL(2, ℝ)} {x y z w : ℝ}
    (hM : (M : Matrix (Fin 2) (Fin 2) ℝ) = !![x, y; z, w]) :
    (↑(edgeHalfTurn * M * edgeHalfTurn⁻¹) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![w, -(u * z); -(uInv * y), x] := by
  simp only [coe_mul, coe_inv, coe_edgeHalfTurn, hM, Matrix.adjugate_fin_two_of,
    Matrix.mul_fin_two]
  apply matrix_eq_of_entries
  · linear_combination w * edgeHeight_mul_inverse
  · linear_combination -z * edgeHeight_sq
  · linear_combination -y * inverseEdgeHeight_sq
  · linear_combination x * edgeHeight_mul_inverse

theorem conjugate_side_zero : edgeHalfTurn * S₀ * edgeHalfTurn⁻¹ = S₀⁻¹ := by
  apply Subtype.ext
  rw [coe_conjugate coe_side_zero, coe_inv, coe_side_zero, Matrix.adjugate_fin_two_of]
  apply matrix_eq_of_entries <;> ring

theorem conjugate_side_one : edgeHalfTurn * S₁ * edgeHalfTurn⁻¹ = S₃⁻¹ * S₀⁻¹ := by
  apply Subtype.ext
  rw [coe_conjugate coe_side_one]
  simp only [coe_mul, coe_inv, coe_side_zero, coe_side_three,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, u, uInv, a]
  apply matrix_eq_of_entries
  · linear_combination -(b / 2) * sqrt2_mul + (t / 2) * sB_mul
  · ring
  · ring
  · linear_combination (b / 2) * sqrt2_mul + (t / 2) * sB_mul

/-- The minus sign disappears in the effective action on the upper half-plane. -/
theorem conjugate_side_two : edgeHalfTurn * S₂ * edgeHalfTurn⁻¹ = -(S₃⁻¹ * S₂ * S₁⁻¹) := by
  apply Subtype.ext
  rw [coe_conjugate coe_side_two]
  simp only [coe_neg, coe_mul, coe_inv, coe_side_one,
    coe_side_two, coe_side_three, Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, u, uInv, a]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.neg_apply, Matrix.of_apply, Fin.zero_eta, Fin.mk_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
  · linear_combination (-1 - t) * sqrt2_mul + (-t - t ^ 2) * sB_mul
  · linear_combination (1 - t ^ 2) * sqrt2_mul +
      (-1 + t + t ^ 2 / 2 + t ^ 2 * b / 2 - t ^ 3 / 2) * sB_mul
  · linear_combination (-1 + t ^ 2) * sqrt2_mul +
      (1 - t - t ^ 2 / 2 + t ^ 2 * b / 2 + t ^ 3 / 2) * sB_mul
  · linear_combination (-1 - t) * sqrt2_mul + (-t - t ^ 2) * sB_mul

theorem conjugate_side_three : edgeHalfTurn * S₃ * edgeHalfTurn⁻¹ = S₀ * S₁⁻¹ := by
  apply Subtype.ext
  rw [coe_conjugate coe_side_three]
  simp only [coe_mul, coe_inv, coe_side_zero, coe_side_one,
    Matrix.adjugate_fin_two_of, Matrix.mul_fin_two, u, uInv, a]
  apply matrix_eq_of_entries
  · linear_combination (b / 2) * sqrt2_mul + (t / 2) * sB_mul
  · ring
  · ring
  · linear_combination -(b / 2) * sqrt2_mul + (t / 2) * sB_mul

end Bolza.SpectralTrace.BolzaTriangleGeometrySideWords
