/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchChart
public import Bolza.PaperSkeleton.BersDraft.HyperellipticMidpoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchAngle

open PaperSkeleton.Model Hyperelliptic HyperellipticQuotientBranchChart HyperellipticMidpoint
open HyperbolicPolygons.Coordinates Real Metric
open scoped UpperHalfPlane

variable {X : GenusTwo}

private theorem dist_center_turn {h : Hyperelliptic X} {z : ℍ} (B : BranchChart h z) (w : ℍ) :
    dist z (B.turn w) = dist z w := by
  simpa only [B.center_fixed] using B.turn.dist_eq z w

/-- In the model chart the centre is the actual geodesic midpoint of
each point and its image. -/
theorem midpoint_turn {h : Hyperelliptic X} {z w : ℍ} (B : BranchChart h z)
    (hw : w ∈ ball z B.radius) : z = midpoint w (B.turn w) := by
  have he := B.distance_to_turn w hw
  apply eq_midpoint_of_dists
  · rw [he]
    ring
  · rw [dist_center_turn B, he]
    ring

/-- The chart involution negates the spatial component in the Lorentz
plane perpendicular to the centre. -/
theorem spatial_component_turn {h : Hyperelliptic X} {z w : ℍ} (B : BranchChart h z)
    (hw : w ∈ ball z B.radius) :
    coord (B.turn w) - cosh (dist z w) • coord z = -(coord w - cosh (dist z w) • coord z) := by
  let c := cosh (dist z w)
  have hc : 2 * c ≠ 0 := mul_ne_zero two_ne_zero (cosh_pos _).ne'
  have hm := coord_midpoint w (B.turn w)
  rw [← midpoint_turn B hw, B.distance_to_turn w hw,
    show 2 * dist z w / 2 = dist z w by ring] at hm
  change coord z = (2 * c)⁻¹ • (coord w + coord (B.turn w)) at hm
  have hsum : coord w + coord (B.turn w) = (2 * c) • coord z := by
    rw [hm, smul_smul, mul_inv_cancel₀ hc, one_smul]
  change coord (B.turn w) - c • coord z = -(coord w - c • coord z)
  calc
    coord (B.turn w) - c • coord z = (coord w + coord (B.turn w)) - coord w - c • coord z := by
      abel
    _ = -(coord w - c • coord z) := by
      rw [hsum, two_mul, add_smul]
      abel

/-- The native unit direction at the centre of the ray towards w,
written in the Lorentz tangent plane. -/
def radialDirection (z w : ℍ) : Vec :=
  (sinh (dist z w))⁻¹ • (coord w - cosh (dist z w) • coord z)

theorem radialDirection_orthogonal (z w : ℍ) : form (coord z) (radialDirection z w) = 0 := by
  unfold radialDirection
  rw [form_smul_right, form_sub_right, form_smul_right, form_coord z w, form_coord_self]
  ring

theorem radialDirection_unit (z w : ℍ) (hw : w ≠ z) :
    form (radialDirection z w) (radialDirection z w) = 1 := by
  let d := dist z w
  have hs : sinh d ≠ 0 := (sinh_pos_iff.mpr (dist_pos.mpr hw.symm)).ne'
  have hzw : form (coord z) (coord w) = -cosh d := form_coord z w
  have hwz : form (coord w) (coord z) = -cosh d := (form_comm _ _).trans hzw
  have hv : form (coord w - cosh d • coord z) (coord w - cosh d • coord z) = sinh d ^ 2 := by
    simp only [form_sub_left, form_sub_right, form_smul_left, form_smul_right,
      form_coord_self, hzw, hwz]
    nlinarith only [cosh_sq_sub_sinh_sq d]
  change form ((sinh d)⁻¹ • (coord w - cosh d • coord z))
    ((sinh d)⁻¹ • (coord w - cosh d • coord z)) = 1
  rw [form_smul_left, form_smul_right, hv]
  field_simp [hs] <;> ring

theorem radialDirection_turn {h : Hyperelliptic X} {z w : ℍ} (B : BranchChart h z)
    (hw : w ∈ ball z B.radius) : radialDirection z (B.turn w) = -radialDirection z w := by
  unfold radialDirection
  rw [dist_center_turn B, spatial_component_turn B hw, smul_neg]

/-- The identified rays have angular separation π in the native tangent
plane. The direction circle of the local model is taken modulo this
antipodal action. -/
theorem angle_turn_eq_pi {h : Hyperelliptic X} {z w : ℍ} (B : BranchChart h z)
    (hw : w ∈ ball z B.radius) (hne : w ≠ z) :
    arccos (form (radialDirection z w) (radialDirection z (B.turn w))) = Real.pi := by
  rw [radialDirection_turn B hw, form_neg_right, radialDirection_unit z w hne, arccos_neg_one]

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchAngle
