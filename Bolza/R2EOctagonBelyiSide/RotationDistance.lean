/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CompactBisectors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Radial monotonicity of displacement for the normalized rotations. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.RotationDistance

open scoped UpperHalfPlane MatrixGroups
open Bolza.R2AOctagonGenerators.MatrixBase (coe_rotation)
open Bolza.R2EOctagonBelyiSide.Points (center)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq)
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)

local notation "matrixRotation" => Bolza.R2AOctagonGenerators.MatrixBase.rotation

private theorem rotation_height (t : ℝ) (z : ℍ) :
    (nativeSL2 (matrixRotation t) z).im =
      z.im / Complex.normSq ((↑(-Real.sin t) : ℂ) * (z : ℂ) + Real.cos t) := by
  rw [nativeSL2_apply]
  simp only [MulAction.compHom_smul_def, UpperHalfPlane.im_smul_eq_div_normSq,
    Matrix.SpecialLinearGroup.det_mapGL, Units.val_one, abs_one, one_mul]
  congr 2 <;> simp [UpperHalfPlane.denom, coe_rotation]

private theorem rotation_difference (t : ℝ) (z : ℍ) :
    (z : ℂ) - (nativeSL2 (matrixRotation t) z : ℂ) =
      ((↑(-Real.sin t) : ℂ) * ((z : ℂ) ^ 2 + 1)) /
        ((↑(-Real.sin t) : ℂ) * (z : ℂ) + Real.cos t) := by
  have hD : ((↑(-Real.sin t) : ℂ) * (z : ℂ) + Real.cos t) ≠ 0 := by
    have he : ((matrixRotation t) 1 0 : ℂ) * (z : ℂ) + ((matrixRotation t) 1 1 : ℂ) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ (matrixRotation t)) z
    simpa [coe_rotation] using he
  have hZ : (nativeSL2 (matrixRotation t) z : ℂ) =
      ((Real.cos t : ℂ) * (z : ℂ) + Real.sin t) /
        ((↑(-Real.sin t) : ℂ) * (z : ℂ) + Real.cos t) := by
    rw [nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [Algebra.algebraMap_self_apply, coe_rotation]
  rw [hZ, eq_div_iff hD, sub_mul, div_mul_cancel₀ _ hD]
  push_cast <;> ring

private theorem cosh_rotation_raw (t : ℝ) (z : ℍ) :
    Real.cosh (dist z (nativeSL2 (matrixRotation t) z)) =
      1 + Real.sin t ^ 2 * Complex.normSq ((z : ℂ) ^ 2 + 1) / (2 * z.im ^ 2) := by
  rw [UpperHalfPlane.cosh_dist, Complex.dist_eq, rotation_difference, rotation_height,
    Complex.sq_norm, Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal]
  generalize hDval : Complex.normSq ((↑(-Real.sin t) : ℂ) * (z : ℂ) + Real.cos t) = D
  have hD : D ≠ 0 := by
    intro hh
    have h := rotation_height t z
    rw [hDval, hh, div_zero] at h
    exact (nativeSL2 (matrixRotation t) z).im_ne_zero h
  field_simp [hD, z.im_ne_zero] <;> ring

private theorem normSq_sq_add_one (z : ℍ) :
    Complex.normSq ((z : ℂ) ^ 2 + 1) = (modulusSq z + 1) ^ 2 - (2 * z.im) ^ 2 := by
  rw [modulusSq_eq]
  simp only [pow_two, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im, add_zero,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

theorem cosh_rotation_displacement (t : ℝ) (z : ℍ) :
    Real.cosh (dist z (nativeSL2 (matrixRotation t) z)) =
      1 + 2 * Real.sin t ^ 2 * (Real.cosh (dist z center) ^ 2 - 1) := by
  rw [cosh_rotation_raw, normSq_sq_add_one, UpperHalfPlane.cosh_dist' z center]
  simp only [center, UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, one_pow, mul_one]
  rw [← modulusSq_eq]
  field_simp [z.im_ne_zero] <;> ring

theorem rotation_displacement_lt (t : ℝ) (hs : Real.sin t ≠ 0) {z w : ℍ}
    (hd : dist z center < dist w center) :
    dist z (nativeSL2 (matrixRotation t) z) < dist w (nativeSL2 (matrixRotation t) w) := by
  have hc := (Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg dist_nonneg).mpr hd
  have hsq := (sq_lt_sq₀ (Real.cosh_pos _).le (Real.cosh_pos _).le).mpr hc
  have hfac : 0 < 2 * Real.sin t ^ 2 := mul_pos (by positivity) (sq_pos_of_ne_zero hs)
  apply (Real.cosh_strictMonoOn.lt_iff_lt dist_nonneg dist_nonneg).mp
  rw [cosh_rotation_displacement, cosh_rotation_displacement]
  exact add_lt_add_right (mul_lt_mul_of_pos_left (sub_lt_sub_right hsq 1) hfac) 1

end Bolza.R2EOctagonBelyiSide.RotationDistance
