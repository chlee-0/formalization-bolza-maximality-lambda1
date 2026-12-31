/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.CompactArithmetic
public import Bolza.R2EOctagonBelyiSide.CompactBisectors
public import Bolza.R2EOctagonBelyiSide.OctagonTopology
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Compactness of both actual quotients from the eight arithmetic side inequalities. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.Compact

open Topology Metric
open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (theta)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.Points (center)
open Bolza.R2EOctagonBelyiSide.CompactArithmetic
open Bolza.R2EOctagonBelyiSide.CompactBisectors
open Bolza.R2EOctagonBelyiSide.OctagonTopology (localDisjoint)
open ThinPartNativeDirichlet (cell translates_cover)
open ThinPartUniformizingAction (compact_quotient)

local notation "T(" z ")" => modulusSq z + 1
local notation "Y(" z ")" => modulusSq z - 1
local notation "X(" z ")" => 2 * UpperHalfPlane.re z

private theorem direction_angle (j : Fin 4) (z : ℍ) :
    direction ((j.val : ℝ) * theta) z =
      Real.cos ((j.val : ℝ) * Real.pi / 4) * Y(z) +
        Real.sin ((j.val : ℝ) * Real.pi / 4) * X(z) := by
  unfold direction theta
  rw [show 2 * ((j.val : ℝ) * (Real.pi / 8)) = (j.val : ℝ) * Real.pi / 4 by ring]

private theorem axial_y (z : ℍ) (hz : z ∈ cell octagonGroup center) :
    |Y(z)| ≤ 11 / 12 * T(z) := by
  have h := directional_bounds z hz (0 : Fin 4) side_height_le
  rw [direction_angle, show (((0 : Fin 4).val : ℝ) * Real.pi / 4) = 0 by norm_num,
    Real.cos_zero, Real.sin_zero, one_mul, zero_mul, add_zero] at h
  exact h

private theorem axial_x (z : ℍ) (hz : z ∈ cell octagonGroup center) :
    |X(z)| ≤ 11 / 12 * T(z) := by
  have h := directional_bounds z hz (2 : Fin 4) side_height_le
  rw [direction_angle, show (((2 : Fin 4).val : ℝ) * Real.pi / 4) = Real.pi / 2 by
    norm_num <;> ring, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_mul, one_mul, zero_add] at h
  exact h

private theorem diagonal_bound {x T : ℝ} (hT : 0 ≤ T)
    (h : |Real.sqrt 2 / 2 * x| ≤ 11 / 12 * T) : |x| ≤ 187 / 144 * T := by
  have hs := Real.sqrt_nonneg 2
  rw [abs_mul, abs_of_nonneg (div_nonneg hs (by norm_num))] at h
  have hm := mul_le_mul_of_nonneg_left h hs
  have he : Real.sqrt 2 * (Real.sqrt 2 / 2 * |x|) = |x| := by
    linear_combination (|x| / 2) * Bolza.BolzaQuaternionOrder.sqrt2_mul
  rw [he] at hm
  have hu := mul_le_mul_of_nonneg_right sqrt_two_le (show 0 ≤ 11 / 12 * T by positivity)
  linarith only [hm, hu]

private theorem diagonal_add (z : ℍ) (hz : z ∈ cell octagonGroup center) :
    |X(z) + Y(z)| ≤ 187 / 144 * T(z) := by
  apply diagonal_bound (add_nonneg (Complex.normSq_nonneg _) zero_le_one)
  have h := directional_bounds z hz (1 : Fin 4) side_height_le
  rw [direction_angle, show (((1 : Fin 4).val : ℝ) * Real.pi / 4) = Real.pi / 4 by norm_num,
    Real.cos_pi_div_four, Real.sin_pi_div_four] at h
  rw [show Real.sqrt 2 / 2 * (X(z) + Y(z)) =
    Real.sqrt 2 / 2 * Y(z) + Real.sqrt 2 / 2 * X(z) by ring]
  exact h

private theorem diagonal_sub (z : ℍ) (hz : z ∈ cell octagonGroup center) :
    |X(z) - Y(z)| ≤ 187 / 144 * T(z) := by
  apply diagonal_bound (add_nonneg (Complex.normSq_nonneg _) zero_le_one)
  have h := directional_bounds z hz (3 : Fin 4) side_height_le
  rw [direction_angle, show (((3 : Fin 4).val : ℝ) * Real.pi / 4) = Real.pi - Real.pi / 4 by
    norm_num <;> ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_four,
    Real.sin_pi_div_four] at h
  rw [show Real.sqrt 2 / 2 * (X(z) - Y(z)) =
    -(Real.sqrt 2 / 2) * Y(z) + Real.sqrt 2 / 2 * X(z) by ring]
  exact h

theorem klein_bound (z : ℍ) (hz : z ∈ cell octagonGroup center) :
    X(z) ^ 2 + Y(z) ^ 2 ≤ 99 / 100 * T(z) ^ 2 :=
  klein_radius_bound (axial_x z hz) (axial_y z hz) (diagonal_add z hz) (diagonal_sub z hz)

private theorem center_cosh_le (z : ℍ) (hz : z ∈ cell octagonGroup center) :
    Real.cosh (dist z center) ≤ 10 := by
  have hb := klein_bound z hz
  have hs : T(z) ^ 2 ≤ (20 * z.im) ^ 2 := by
    rw [modulusSq_eq] at hb ⊢
    nlinarith only [hb]
  have hlin : T(z) ≤ 20 * z.im :=
    (sq_le_sq₀ (add_nonneg (Complex.normSq_nonneg _) zero_le_one)
    (mul_nonneg (by norm_num : 0 ≤ (20 : ℝ)) z.im_pos.le)).mp hs
  rw [UpperHalfPlane.cosh_dist']
  simp only [center, UpperHalfPlane.I_re, UpperHalfPlane.I_im, sub_zero, one_pow, mul_one]
  apply (div_le_iff₀ (mul_pos (by norm_num) z.im_pos)).mpr
  rw [← modulusSq_eq]
  linarith only [hlin]

/-- A closed hyperbolic ball contains the entire nearest-orbit cell. -/
theorem cell_subset_ball : cell octagonGroup center ⊆ closedBall center (Real.arcosh 10) := by
  intro z hz
  have hc := center_cosh_le z hz
  rw [← Real.cosh_arcosh (by norm_num : (1 : ℝ) ≤ 10)] at hc
  simpa only [mem_closedBall, abs_of_nonneg dist_nonneg,
    abs_of_nonneg (Real.arcosh_nonneg (by norm_num : (1 : ℝ) ≤ 10))]
    using Real.cosh_le_cosh.mp hc

instance octagonCompact : CompactSpace XOct := by
  apply compact_quotient octagonGroup (closedBall center (Real.arcosh 10)) (isCompact_closedBall _ _)
  intro z
  obtain ⟨g, w, hw, he⟩ := translates_cover octagonGroup localDisjoint center z
  exact ⟨g, w, cell_subset_ball hw, he⟩

instance triangleCompact : CompactSpace TriangleQuotient :=
  Function.Surjective.compactSpace triangleMap_continuous triangleMap_surjective

end Bolza.R2EOctagonBelyiSide.Compact
