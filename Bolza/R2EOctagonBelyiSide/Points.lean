/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Action
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! The center and midpoint in the R2a coordinates. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.Points

open scoped UpperHalfPlane MatrixGroups
open Bolza.R2AOctagonGenerators.MatrixBase (R H D theta a b u uInv u_mul_uInv coe_rotation
  coe_H coe_D)
open Bolza.R2AOctagonGenerators.MatrixRelations (coe_R_pow_four)
open Bolza.R2EOctagonBelyiSide.Action
open ThinPartUniformizingAction (nativeSL2_apply)

theorem one_lt_u : 1 < u := by
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  unfold u a
  linarith

/-- The point of the imaginary axis at height `y`. -/
def vertical (y : ℝ) (hy : 0 < y) : ℍ :=
  ⟨(y : ℂ) * Complex.I, by simpa [Complex.mul_im] using hy⟩

abbrev center : ℍ := UpperHalfPlane.I

def midpoint : ℍ := vertical u (lt_trans zero_lt_one one_lt_u)

private theorem denom_ne (g : SL(2, ℝ)) (z : ℍ) :
    (g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ) ≠ 0 :=
  UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z

theorem rotation_center : Action.rotation center = center := by
  apply UpperHalfPlane.coe_injective
  rw [Action.rotation, nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply]
  apply (div_eq_iff (denom_ne R center)).mpr
  rw [show (center : ℂ) = Complex.I from rfl]
  simp [R, coe_rotation, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im]

theorem halfTurn_midpoint : halfTurn midpoint = midpoint := by
  apply UpperHalfPlane.coe_injective
  rw [halfTurn, nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply]
  apply (div_eq_iff (denom_ne H midpoint)).mpr
  have he := u_mul_uInv
  simp [coe_H, midpoint, vertical, Complex.ext_iff, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im]
  nlinarith only [congrArg (fun x : ℝ => x * u) he]

theorem rotation_pow_four_ne_one : Action.rotation ^ 4 ≠ 1 := by
  intro he
  let z := vertical 2 (by norm_num)
  have hz : ((R ^ 4) • z : ℍ) = z := by
    have hz := congrArg (fun f : ℍ ≃ᵢ ℍ => f z) he
    rw [Action.rotation, ← map_pow, nativeSL2_apply] at hz
    exact hz
  have hc := congrArg (fun w : ℍ => (w : ℂ)) hz
  rw [UpperHalfPlane.coe_specialLinearGroup_apply] at hc
  simp only [Algebra.algebraMap_self_apply] at hc
  have hh := (div_eq_iff (denom_ne (R ^ 4) z)).mp hc
  have hr := congrArg Complex.re hh
  have hm : (R : Matrix (Fin 2) (Fin 2) ℝ) ^ 4 = !![0, 1; -1, 0] := by
    rw [← Matrix.SpecialLinearGroup.coe_pow, coe_R_pow_four]
  norm_num [hm, z, vertical, Complex.mul_re, Complex.mul_im] at hr

/-- These are rotations about the fixed point for the actual upper half-plane action. -/
theorem r_pow_center (n : ℕ) : ((r ^ n : triangleGroup) : ℍ ≃ᵢ ℍ) center = center := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Subgroup.coe_mul, IsometryEquiv.mul_apply, ih]
    exact rotation_center

end Bolza.R2EOctagonBelyiSide.Points
