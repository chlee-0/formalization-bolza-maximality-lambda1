/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Points
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! The fixed point of the third triangle motion in the R2a coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.Vertex

open scoped UpperHalfPlane MatrixGroups
open Matrix.SpecialLinearGroup
open Bolza.R2AOctagonGenerators.MatrixBase
open Bolza.R2AOctagonGenerators.MatrixRelations (R_pow_eight)
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply nativeSL2_neg_one)
open Bolza.R2EOctagonBelyiSide.Action (r h r_pow_eight triangleGroup)
open Bolza.R2EOctagonBelyiSide.Points (center rotation_center)

local notation "matrixRotation" => Bolza.R2AOctagonGenerators.MatrixBase.rotation
local notation "s" => Real.sin theta
local notation "c" => Real.cos theta

private theorem s_pos : 0 < s :=
  Real.sin_pos_of_pos_of_lt_pi (by unfold theta; linarith [Real.pi_pos])
    (by unfold theta; linarith [Real.pi_pos])

private theorem c_pos : 0 < c :=
  Real.cos_pos_of_mem_Ioo
    ⟨by unfold theta; linarith [Real.pi_pos], by unfold theta; linarith [Real.pi_pos]⟩

private theorem uInv_pos : 0 < uInv := by
  rw [uInv_eq_inv]
  exact inv_pos.mpr (lt_trans zero_lt_one Points.one_lt_u)

theorem a_mul_s : a * s = c := by
  have hsq2 := Bolza.BolzaQuaternionOrder.sqrt2_mul
  have hroot : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg _
  have h2 : Real.sqrt 2 < 2 := by nlinarith [sq_nonneg (Real.sqrt 2 - 1)]
  have hs2 : s ^ 2 = (2 - Real.sqrt 2) / 4 := by
    rw [theta, Real.sin_pi_div_eight, div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have hc2 : c ^ 2 = (2 + Real.sqrt 2) / 4 := by
    rw [theta, Real.cos_pi_div_eight, div_pow, Real.sq_sqrt (by linarith)]
    norm_num
  have he : (a * s) ^ 2 = c ^ 2 := by
    rw [mul_pow, hs2, hc2, a]
    linear_combination -(Real.sqrt 2 / 4) * hsq2
  have ha : 0 < a * s := mul_pos (by unfold a; linarith) s_pos
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_right (by linarith [c_pos])

private def A : ℝ := s * uInv
private def B : ℝ := -(c * u)
private def C : ℝ := c * uInv
private def E : ℝ := s * u

private theorem C_pos : 0 < C := mul_pos c_pos uInv_pos

private theorem coe_RH : (↑(R * H) : Matrix (Fin 2) (Fin 2) ℝ) = !![A, B; C, E] := by
  rw [coe_mul, R, coe_rotation, coe_H, Matrix.mul_fin_two]
  apply matrix_eq_of_entries <;> simp only [A, B, C, E] <;> ring

private theorem trace_RH : A + E = 2 * c := by
  unfold A E uInv u
  linear_combination 2 * a_mul_s

private theorem det_RH : A * E - B * C = 1 := by
  have hd := (R * H).property
  rw [coe_RH, Matrix.det_fin_two_of] at hd
  exact hd

def vertexReal : ℝ := (s * uInv - c) / (c * uInv)
def vertexImag : ℝ := s / (c * uInv)

local notation "x" => vertexReal
local notation "y" => vertexImag

private theorem y_pos : 0 < y := div_pos s_pos C_pos

private theorem C_mul_x : C * x = A - c := by
  change C * ((A - c) / C) = A - c
  field_simp [C_pos.ne']

private theorem C_mul_y : C * y = s := by
  change C * (s / C) = s
  field_simp [C_pos.ne']

/-- The fixed point of the product R H, for the triangle on the left of the oriented
center-to-midpoint segment. -/
def vertex : ℍ :=
  ⟨(x : ℂ) + (y : ℂ) * Complex.I, by simpa [Complex.mul_im] using y_pos⟩

theorem vertex_re : vertex.re = x := by
  change ((x : ℂ) + (y : ℂ) * Complex.I).re = x
  simp [Complex.mul_re]

theorem vertex_im : vertex.im = y := by
  change ((x : ℂ) + (y : ℂ) * Complex.I).im = y
  simp [Complex.mul_im]

private theorem upper_left : A * y = y * c + x * s := by
  linear_combination x * C_mul_y - y * C_mul_x

private theorem upper_right : A * x + B = -s * y + x * c := by
  apply mul_left_cancel₀ C_pos.ne'
  linear_combination (A - c) * C_mul_x + s * C_mul_y - det_RH +
    A * trace_RH + Real.sin_sq_add_cos_sq theta

private theorem lower_right : C * x + E = c := by
  linarith [C_mul_x, trace_RH]

/-- The third triangle motion is the negative eighth-turn about the specified vertex. -/
theorem vertex_conjugacy : (R * H) * vertex.toSL2R = vertex.toSL2R * matrixRotation (-theta) := by
  apply Subtype.ext
  rw [coe_mul (R * H) vertex.toSL2R, coe_mul vertex.toSL2R (matrixRotation (-theta)), coe_RH]
  simp only [UpperHalfPlane.coe_toSL2R, vertex_re, vertex_im, coe_rotation,
    Real.cos_neg, Real.sin_neg, neg_neg, Matrix.mul_fin_two]
  have hsq := Real.sq_sqrt y_pos.le
  have hne := (Real.sqrt_pos.2 y_pos).ne'
  apply matrix_eq_of_entries
  · field_simp [hne]
    linear_combination (A - c) * hsq + upper_left
  · field_simp [hne]
    linear_combination s * hsq + upper_right
  · field_simp [hne]
    linear_combination C * hsq + C_mul_y
  · field_simp [hne]
    linear_combination lower_right

theorem product_vertex : ((r * h : triangleGroup) : ℍ ≃ᵢ ℍ) vertex = vertex := by
  have hr : R • center = center := rotation_center
  have hi : matrixRotation (-theta) • center = center := by
    rw [← rotation_inv, ← R]
    calc
      R⁻¹ • center = R⁻¹ • (R • center) := congrArg (fun z : ℍ => R⁻¹ • z) hr.symm
      _ = center := inv_smul_smul R center
  have he := congrArg (fun g : SL(2, ℝ) => g • center) vertex_conjugacy
  simp only [mul_smul, UpperHalfPlane.toSL2R_smul_I, hi] at he
  change (nativeSL2 R * nativeSL2 H) vertex = vertex
  rw [← map_mul, nativeSL2_apply]
  exact (mul_smul R H vertex).trans he

theorem product_pow_eight : (r * h : triangleGroup) ^ 8 = 1 := by
  let p := vertex.toSL2R
  have hconj : R * H = p * matrixRotation (-theta) * p⁻¹ :=
    eq_mul_inv_of_mul_eq vertex_conjugacy
  have hrot : nativeSL2 (matrixRotation (-theta)) ^ 8 = 1 := by
    rw [← rotation_inv, ← R, map_inv, inv_pow, ← map_pow, R_pow_eight, nativeSL2_neg_one,
      inv_one]
  apply Subtype.ext
  change (nativeSL2 R * nativeSL2 H) ^ 8 = 1
  rw [← map_mul, hconj, map_mul, map_mul, map_inv, conj_pow, hrot, mul_one, mul_inv_cancel]

end Bolza.R2EOctagonBelyiSide.Vertex
