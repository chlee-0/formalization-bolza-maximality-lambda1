/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CompactBisectors
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-! A square root of the midpoint half-turn moves the center by less than the systole. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.MidpointGeometry

open scoped UpperHalfPlane MatrixGroups
open Bolza.R2AOctagonGenerators.MatrixBase (R H D a u uInv u_mul_uInv)
open Bolza.R2AOctagonGenerators.MatrixRelations (H_mul_R_pow_four)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Points (center vertical one_lt_u r_pow_center)
open Bolza.R2EOctagonBelyiSide.CompactBisectors
open ThinPartUniformizingAction (nativeSL2)
open WPNativeBolzaEvaluation (systole systole_pos)

theorem u_square : u ^ 2 + 1 = 2 * a * u := by
  have he : u + uInv = 2 * a := by unfold u uInv; ring
  linear_combination u * he - u_mul_uInv

theorem halfTurn_center : halfTurn center = vertical (u ^ 2) (sq_pos_of_pos u_pos) := by
  have hm : halfTurn * Action.rotation ^ 4 = nativeSL2 D := by
    change nativeSL2 H * nativeSL2 R ^ 4 = _
    rw [← map_pow, ← map_mul, H_mul_R_pow_four]
  have hc : (Action.rotation ^ 4) center = center := r_pow_center 4
  have he := congrArg (fun g : ℍ ≃ᵢ ℍ => g center) hm
  rw [IsometryEquiv.mul_apply, hc, d_center] at he
  exact he

theorem halfTurn_center_ne : halfTurn center ≠ center := by
  intro he
  have him := congrArg UpperHalfPlane.im (halfTurn_center.symm.trans he)
  rw [vertical_im] at him
  have hsq : 1 < u ^ 2 := by
    simpa only [one_pow] using (sq_lt_sq₀ zero_le_one u_pos.le).mpr one_lt_u
  exact ne_of_gt hsq (him.trans UpperHalfPlane.I_im)

theorem midpoint_cosh : Real.cosh (dist center Points.midpoint) = a := by
  rw [UpperHalfPlane.cosh_dist']
  simp [Points.midpoint, center, vertical_re, vertical_im]
  apply (div_eq_iff (mul_ne_zero (by norm_num) u_pos.ne')).mpr
  linarith only [u_square]

theorem systole_eq_twice_midpoint : systole = 2 * dist center Points.midpoint := by
  have h : dist center Points.midpoint = Real.arcosh a := by
    rw [← midpoint_cosh, Real.arcosh_cosh dist_nonneg]
  change 2 * Real.arcosh a = _
  rw [h]

private theorem equal_dist_modulus (z : ℍ)
    (he : dist z center = dist z (vertical (u ^ 2) (sq_pos_of_pos u_pos))) :
    modulusSq z = u ^ 2 := by
  have hc := (ThinPartNativeHalfspaces.distance_eq_iff_cut z _ _).mp he
  simp only [ThinPartNativeHalfspaces.cut, ThinPartNativeHalfspaces.coordinates,
    center, UpperHalfPlane.I_re, UpperHalfPlane.I_im, vertical_re, vertical_im] at hc
  have he' : (u ^ 2 - 1) * (modulusSq z - u ^ 2) = 0 := by
    rw [modulusSq_eq]
    linear_combination hc
  have hsq : 1 < u ^ 2 := by
    simpa only [one_pow] using (sq_lt_sq₀ zero_le_one u_pos.le).mpr one_lt_u
  exact sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (sub_pos.mpr hsq).ne')

private theorem quarter_center_cosh (k : ℍ ≃ᵢ ℍ) (hk : k Points.midpoint = Points.midpoint)
    (hsq : k ^ 2 = halfTurn) : Real.cosh (dist (k center) center) = a ^ 2 := by
  let z := k center
  have hkz : k z = halfTurn center := by
    have he := congrArg (fun g : ℍ ≃ᵢ ℍ => g center) hsq
    simpa only [z, pow_two, IsometryEquiv.mul_apply] using he
  have hd : dist z (vertical (u ^ 2) (sq_pos_of_pos u_pos)) = dist z center := by
    have he := k.dist_eq center z
    rwa [hkz, halfTurn_center, dist_comm center z] at he
  have hp := equal_dist_modulus z hd.symm
  have hm : dist z Points.midpoint = dist center Points.midpoint := by
    simpa only [z, hk] using k.dist_eq center Points.midpoint
  have hMc : Real.cosh (dist z Points.midpoint) = a := (congrArg Real.cosh hm).trans midpoint_cosh
  rw [UpperHalfPlane.cosh_dist'] at hMc
  simp only [Points.midpoint, vertical_re, vertical_im, sub_zero] at hMc
  rw [← modulusSq_eq, hp] at hMc
  have hpos : 0 < 2 * z.im := mul_pos (by norm_num) z.im_pos
  have he := (div_eq_iff (mul_pos hpos u_pos).ne').mp hMc
  have hy : u = a * z.im := by
    apply mul_left_cancel₀ u_pos.ne'
    linear_combination he / 2
  change Real.cosh (dist z center) = _
  rw [UpperHalfPlane.cosh_dist']
  simp only [center, UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, one_pow, mul_one]
  rw [← modulusSq_eq, hp, u_square, hy]
  apply (div_eq_iff hpos.ne').mpr
  ring

theorem quarter_center_lt_systole (k : ℍ ≃ᵢ ℍ) (hk : k Points.midpoint = Points.midpoint)
    (hsq : k ^ 2 = halfTurn) : dist (k center) center < systole := by
  apply (Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg systole_pos.le).mp
  rw [quarter_center_cosh k hk hsq, SystoleTrace.cosh_systole]
  unfold a
  nlinarith only [Bolza.BolzaQuaternionOrder.sqrt2_mul, Real.sqrt_nonneg 2]

end Bolza.R2EOctagonBelyiSide.MidpointGeometry
