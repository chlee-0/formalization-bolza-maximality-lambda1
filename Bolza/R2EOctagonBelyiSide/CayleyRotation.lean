/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCayleySchwarz
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Centered complex coordinates for the finite triangle stabilizers. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.CayleyRotation

open Set Metric
open scoped UpperHalfPlane ContDiff Manifold
open ThinPartCayleySchwarz

local notation "IC" => 𝓘(ℂ)

/-- The other inverse identity for the project's centered Cayley coordinate. -/
theorem toDisk_fromDisk (z : ℍ) {w : ℂ} (hw : ‖w‖ < 1) :
    toDisk z (fromDisk z w : ℂ) = w := by
  have hd : inverseExpr z w - (starRingEnd ℂ) (z : ℂ) ≠ 0 := by
    rw [← fromDisk_coe z w hw]
    exact denominator_ne z _
  rw [fromDisk_coe z w hw, toDisk, div_eq_iff hd, inverseExpr]
  field_simp [one_sub_ne w hw] <;> ring

theorem toDisk_injective (z : ℍ) : Function.Injective (fun w : ℍ => toDisk z w) := by
  intro x y he
  simpa only [fromDisk_toDisk] using congrArg (fromDisk z) he

/-- The literal Cayley coordinate, with the full open unit disk as target. -/
def diskChart (z : ℍ) : OpenPartialHomeomorph ℍ ℂ where
  toPartialEquiv := {
    toFun := fun w => toDisk z w
    invFun := fromDisk z
    source := univ
    target := ball 0 1
    map_source' := fun w _ => mem_ball_zero_iff.mpr (toDisk_lt z w)
    map_target' := fun _ _ => mem_univ _
    left_inv' := fun w _ => fromDisk_toDisk z w
    right_inv' := fun _ hw => toDisk_fromDisk z (mem_ball_zero_iff.mp hw) }
  open_source := isOpen_univ
  open_target := isOpen_ball
  continuousOn_toFun := (toDisk_analytic z).continuous.continuousOn
  continuousOn_invFun := fun w hw =>
    ((fromDisk_analyticAt z w (mem_ball_zero_iff.mp hw)).continuousAt).continuousWithinAt

private theorem normalized_norm_of_isometry (f : ℍ ≃ᵢ ℍ) (z : ℍ)
    {w : ℂ} (hw : ‖w‖ < 1) : ‖normalized f z w‖ = ‖w‖ := by
  unfold normalized
  rw [toDisk_norm, f.dist_eq, ← toDisk_norm, toDisk_fromDisk z hw]

/-- A holomorphic isometry fixing the center acts in the Cayley coordinate by a unit scalar. -/
theorem exists_cayley_multiplier (f : ℍ ≃ᵢ ℍ) (hf : ContMDiff IC IC ω f)
    (z : ℍ) (hz : f z = z) :
    ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ w : ℍ, toDisk z (f w) = ζ * toDisk z w := by
  have hzero : normalized f z 0 = 0 := normalized_zero f z
  let v : ℂ := 1 / 2
  have hv : ‖v‖ < 1 := by
    change ‖(1 : ℂ) / 2‖ < 1
    rw [norm_div, norm_one, Complex.norm_two]
    norm_num
  have hvne : v ≠ 0 := by norm_num [v]
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hvne
  have hslope : ‖dslope (normalized f z) 0 v‖ = (1 : ℝ) / 1 := by
    rw [dslope_of_ne _ hvne, slope_def_module, sub_zero, hzero, sub_zero, norm_smul,
      norm_inv, normalized_norm_of_isometry f z hv, inv_mul_cancel₀ hvn, div_one]
  have hmaps : MapsTo (normalized f z) (ball 0 1) (closedBall (normalized f z 0) 1) := by
    rw [hzero]
    exact normalized_maps f z
  obtain ⟨ζ, hζ, he⟩ := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div'
    (normalized_differentiable f hf z) hmaps ⟨v, mem_ball_zero_iff.mpr hv, hslope⟩
  refine ⟨ζ, by simpa only [div_one] using hζ, fun w => ?_⟩
  have hew := he (mem_ball_zero_iff.mpr (toDisk_lt z w))
  change normalized f z (toDisk z w) = normalized f z 0 + (toDisk z w - 0) • ζ at hew
  rw [hzero, sub_zero, zero_add, smul_eq_mul, normalized, fromDisk_toDisk, hz] at hew
  exact hew.trans (mul_comm _ _)

theorem cayley_multiplier_pow (f : ℍ ≃ᵢ ℍ) (z : ℍ) (ζ : ℂ)
    (hζ : ∀ w : ℍ, toDisk z (f w) = ζ * toDisk z w) (n : ℕ) (w : ℍ) :
    toDisk z ((f ^ n) w) = ζ ^ n * toDisk z w := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ' f n, IsometryEquiv.mul_apply, hζ, ih, pow_succ' ζ n, mul_assoc]

end Bolza.R2EOctagonBelyiSide.CayleyRotation
