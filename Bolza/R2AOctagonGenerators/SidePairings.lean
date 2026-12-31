/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2AOctagonGenerators.MatrixBase
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The four conjugation identities use the existing lifts in the quaternion order. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2AOctagonGenerators.SidePairings

open scoped MatrixGroups
open Matrix.SpecialLinearGroup
open Bolza.BolzaQuaternionOrder
open Bolza.R2AOctagonGenerators.MatrixBase

private theorem coe_rotation_conj_D (t : ℝ) :
    (↑((rotation t)⁻¹ * D * rotation t) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a + b * Real.cos (2 * t), b * Real.sin (2 * t);
         b * Real.sin (2 * t), a - b * Real.cos (2 * t)] := by
  simp only [rotation_inv, coe_mul, coe_rotation, coe_D, Real.sin_neg, Real.cos_neg,
    Matrix.mul_fin_two, u, uInv, Real.cos_two_mul, Real.sin_two_mul]
  apply matrix_eq_of_entries
  · linear_combination (a - b) * Real.cos_sq_add_sin_sq t
  · ring
  · ring
  · linear_combination (a + b) * Real.cos_sq_add_sin_sq t

private theorem coe_R_conj_D (j : ℕ) :
    (↑((R ^ j)⁻¹ * D * R ^ j) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![a + b * Real.cos ((j : ℝ) * Real.pi / 4), b * Real.sin ((j : ℝ) * Real.pi / 4);
         b * Real.sin ((j : ℝ) * Real.pi / 4), a - b * Real.cos ((j : ℝ) * Real.pi / 4)] := by
  rw [R, rotation_pow, coe_rotation_conj_D,
    show 2 * ((j : ℝ) * theta) = (j : ℝ) * Real.pi / 4 by unfold theta; ring]

theorem g0_eq_conj : toSL g0 g0_norm = (R ^ (0 : ℕ))⁻¹ * D * R ^ (0 : ℕ) := by
  apply Subtype.ext
  change iotaM g0 = _
  rw [coe_R_conj_D, show (↑(0 : ℕ) : ℝ) * Real.pi / 4 = 0 by simp,
    Real.cos_zero, Real.sin_zero]
  simp only [iotaM, g0, mat, map_add, map_one, map_zero, embR_rt, a]
  apply matrix_eq_of_entries <;> ring

theorem g1_eq_conj : toSL g1 g1_norm = (R ^ (1 : ℕ))⁻¹ * D * R ^ (1 : ℕ) := by
  apply Subtype.ext
  change iotaM g1 = _
  rw [coe_R_conj_D, show (↑(1 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 4 by simp,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp only [iotaM, g1, mat, map_add, map_one, map_zero, embR_rt, a]
  apply matrix_eq_of_entries <;> ring

theorem g2_eq_conj : toSL g2 g2_norm = (R ^ (2 : ℕ))⁻¹ * D * R ^ (2 : ℕ) := by
  apply Subtype.ext
  change iotaM g2 = _
  rw [coe_R_conj_D, show (↑(2 : ℕ) : ℝ) * Real.pi / 4 = Real.pi / 2 by norm_num <;> ring,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [iotaM, g2, mat, map_add, map_one, map_zero, map_neg, embR_rt, a]
  apply matrix_eq_of_entries
  · linear_combination (b / 2) * sqrt2_mul
  · linear_combination (b / 2) * sqrt2_mul
  · linear_combination (b / 2) * sqrt2_mul
  · linear_combination (-b / 2) * sqrt2_mul

theorem g3_eq_conj : toSL g3 g3_norm = (R ^ (3 : ℕ))⁻¹ * D * R ^ (3 : ℕ) := by
  apply Subtype.ext
  change iotaM g3 = _
  rw [coe_R_conj_D, show (↑(3 : ℕ) : ℝ) * Real.pi / 4 = Real.pi - Real.pi / 4 by
    norm_num <;> ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four, Real.sin_pi_div_four]
  simp only [iotaM, g3, mat, map_add, map_one, map_zero, map_neg, embR_rt, a]
  apply matrix_eq_of_entries <;> ring

end Bolza.R2AOctagonGenerators.SidePairings
