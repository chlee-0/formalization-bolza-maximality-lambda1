/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2AOctagonGenerators.MatrixBase
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2AOctagonGenerators.MatrixRelations

open scoped MatrixGroups
open Matrix.SpecialLinearGroup
open Bolza.R2AOctagonGenerators.MatrixBase

theorem coe_R_pow_four : (↑(R ^ 4) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; -1, 0] := by
  have hθ : (↑(4 : ℕ) : ℝ) * theta = Real.pi / 2 := by
    norm_num [theta] <;> ring
  rw [R, rotation_pow, hθ, coe_rotation, Real.cos_pi_div_two, Real.sin_pi_div_two]

theorem H_mul_R_pow_four : H * R ^ 4 = D := by
  apply Subtype.ext
  simp only [coe_mul, coe_H, coe_R_pow_four, coe_D, Matrix.mul_fin_two]
  apply matrix_eq_of_entries <;> ring

theorem R_pow_eight : R ^ 8 = (-1 : SL(2, ℝ)) := by
  have hθ : (↑(8 : ℕ) : ℝ) * theta = Real.pi := by
    norm_num [theta] <;> ring
  rw [R, rotation_pow, hθ]
  apply Subtype.ext
  rw [coe_rotation, coe_neg, coe_one, Matrix.one_fin_two, Real.cos_pi, Real.sin_pi]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp

theorem H_pow_two : H ^ 2 = (-1 : SL(2, ℝ)) := by
  rw [pow_two]
  apply Subtype.ext
  simp only [coe_mul, coe_H, coe_neg, coe_one, Matrix.one_fin_two, Matrix.mul_fin_two]
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [u_mul_uInv, mul_comm uInv u]

theorem R_pow_four_conj_D : R ^ 4 * D * (R ^ 4)⁻¹ = D⁻¹ := by
  apply Subtype.ext
  simp only [coe_mul, coe_inv, coe_R_pow_four, coe_D, Matrix.adjugate_fin_two_of,
    Matrix.mul_fin_two]
  apply matrix_eq_of_entries <;> ring

/-- The quotient map from the real special linear group to its projective group. -/
abbrev project : SL(2, ℝ) →* PSL(2, ℝ) :=
  QuotientGroup.mk' (Subgroup.center (SL(2, ℝ)))

private theorem project_neg_one : project (-1) = 1 := by
  apply (QuotientGroup.eq_one_iff (N := Subgroup.center (SL(2, ℝ))) (-1)).mpr
  rw [Subgroup.mem_center_iff]
  intro g
  rw [neg_mul, mul_neg, one_mul, mul_one]

theorem project_R_pow_eight : project R ^ 8 = 1 := by
  rw [← map_pow, R_pow_eight, project_neg_one]

theorem project_H_pow_two : project H ^ 2 = 1 := by
  rw [← map_pow, H_pow_two, project_neg_one]

theorem project_R_pow_four_conj_D :
    project R ^ 4 * project D * (project R ^ 4)⁻¹ = (project D)⁻¹ := by
  simpa only [map_mul, map_pow, map_inv] using congrArg project R_pow_four_conj_D

end Bolza.R2AOctagonGenerators.MatrixRelations
