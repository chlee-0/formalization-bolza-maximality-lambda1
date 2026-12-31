/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.MidpointGeometry
public import Bolza.PaperSkeleton.ClosedGeodesicsVertical
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisGeometry

open scoped UpperHalfPlane MatrixGroups
open R2EOctagonBelyiSide.Action (octagonGroup)
open R2EOctagonBelyiSide.Points (center one_lt_u vertical)
open R2EOctagonBelyiSide.CompactBisectors (u_pos vertical_re vertical_im)
open R2EOctagonBelyiSide.MidpointGeometry (systole_eq_twice_midpoint)
open R2AOctagonGenerators.MatrixBase (D u uInv u_mul_uInv coe_D uInv_eq_inv)
open ThinPartFermi (lift axis_distance)
open PaperSkeleton.ClosedGeodesicsVertical (vertical_coordinates vertical_zero)
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)
open WPNativeBolzaEvaluation (systole)

def axisLine (t : ℝ) : ℍ := lift 1 (0, t)

theorem axis_isometry : Isometry axisLine :=
  Isometry.of_dist_eq fun t s => by
    change dist (lift 1 (0, t)) (lift 1 (0, s)) = dist t s
    rw [axis_distance, one_mul, Real.dist_eq]

theorem axis_zero : axisLine 0 = center := vertical_zero 1

theorem axis_eq_vertical (t : ℝ) : axisLine t = vertical (Real.exp t) (Real.exp_pos t) := by
  unfold axisLine
  apply UpperHalfPlane.ext_re_im
  · rw [(vertical_coordinates 1 _).1, vertical_re]
  · rw [(vertical_coordinates 1 _).2, one_mul, vertical_im]

private theorem axis_log : axisLine (Real.log u) = R2EOctagonBelyiSide.Points.midpoint := by
  rw [axis_eq_vertical, R2EOctagonBelyiSide.Points.midpoint]
  apply UpperHalfPlane.ext_re_im
  · rw [vertical_re, vertical_re]
  · rw [vertical_im, vertical_im, Real.exp_log u_pos]

theorem systole_eq_log : systole = 2 * Real.log u := by
  rw [systole_eq_twice_midpoint, ← axis_zero, ← axis_log, axis_isometry.dist_eq,
    Real.dist_eq, zero_sub, abs_neg, abs_of_pos (Real.log_pos one_lt_u)]

theorem axis_half : axisLine (systole / 2) = R2EOctagonBelyiSide.Points.midpoint := by
  rw [systole_eq_log, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), axis_log]

theorem side_mem : nativeSL2 D ∈ octagonGroup := by
  change nativeSL2 D ∈ BolzaQuaternionOrder.lambdaB.map nativeSL2
  rw [R2AOctagonGenerators.lambdaB_eq_closure]
  exact ⟨D, Subgroup.subset_closure ⟨(0 : Fin 4), by simp⟩, rfl⟩

private theorem side_action (z : ℍ) :
    (nativeSL2 D z : ℂ) = (u : ℂ) ^ 2 * (z : ℂ) := by
  have hInv : 0 < uInv := uInv_eq_inv ▸ inv_pos.mpr u_pos
  have hn : (uInv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hInv.ne'
  have hprod : (u : ℂ) * (uInv : ℂ) = 1 := by exact_mod_cast u_mul_uInv
  rw [nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp [Algebra.algebraMap_self_apply, coe_D, div_eq_iff hn]
  linear_combination (- (u : ℂ) * (z : ℂ)) * hprod

theorem axis_shift (t : ℝ) : nativeSL2 D (axisLine t) = axisLine (t + systole) := by
  have hs : Real.exp systole = u ^ 2 := by
    rw [systole_eq_log, two_mul, Real.exp_add, Real.exp_log u_pos, pow_two]
  apply UpperHalfPlane.coe_injective
  rw [side_action, axis_eq_vertical t, axis_eq_vertical (t + systole)]
  change (u : ℂ) ^ 2 * ((Real.exp t : ℂ) * Complex.I) = (Real.exp (t + systole) : ℂ) * Complex.I
  rw [Real.exp_add, hs, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

end Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisGeometry
