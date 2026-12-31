/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Corners
import Bolza.HyperbolicPolygons.FanAngleCoordinates
import Bolza.ThinPartTriangleAngles
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCornerIsometry

open Real
open ThinPartFermi (upperMetric)
open ThinPartTriangleDirections ThinPartTriangleSquare ThinPartTriangleAngles
open HyperbolicPolygons.Coordinates HyperbolicPolygons.Corners HyperbolicPolygons.FanAngleCoordinates
open scoped UpperHalfPlane

private def tangentScale (x p : ℍ) : ℝ := scale x p 0 / p.im

private theorem tangentScale_pos {x p : ℍ} (h : x ≠ p) : 0 < tangentScale x p :=
  div_pos (scale_pos x p h 0 ⟨le_rfl, zero_le_one⟩) p.im_pos

private theorem tangent_form_outgoing (x p q : ℍ) :
    form (tangent x p) (tangent x q) =
      (tangentScale x p * tangentScale x q) * upperMetric x (outgoing x p) (outgoing x q) := by
  rw [tangent_velocity_form, outgoing_velocity x p, outgoing_velocity x q]
  unfold tangentScale upperMetric
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  field_simp [x.im_ne_zero, p.im_ne_zero, q.im_ne_zero] <;> ring

private theorem tangentScale_sq (x p : ℍ) : tangentScale x p ^ 2 = cosh (dist x p) ^ 2 - 1 := by
  simpa only [tangent_form_outgoing, outgoing_unit, mul_one, dist_self, cosh_zero, pow_two]
    using tangent_form x p p

private theorem tangentScale_isometry (g : ℍ ≃ᵢ ℍ) {x p : ℍ} (h : x ≠ p) :
    tangentScale (g x) (g p) = tangentScale x p := by
  apply (sq_eq_sq₀ (tangentScale_pos (g.injective.ne h)).le (tangentScale_pos h).le).mp
  rw [tangentScale_sq, tangentScale_sq, g.dist_eq]

/-- Hyperbolic isometries preserve the native metric corner. This uses
the normalized Lorentz pairing of the original-coordinate outgoing vectors. -/
theorem corner_isometry (g : ℍ ≃ᵢ ℍ) {x p q : ℍ} (hp : x ≠ p) (hq : x ≠ q) :
    corner (g x) (g p) (g q) = corner x p q := by
  have hform : form (tangent (g x) (g p)) (tangent (g x) (g q)) =
      form (tangent x p) (tangent x q) := by
    simp only [tangent_form, g.dist_eq]
  rw [tangent_form_outgoing, tangent_form_outgoing, tangentScale_isometry g hp,
    tangentScale_isometry g hq] at hform
  exact congrArg arccos (mul_left_cancel₀
    (ne_of_gt (mul_pos (tangentScale_pos hp) (tangentScale_pos hq))) hform)

private theorem corner_strict_unoriented {x p q : ℍ} (hd : determinant x p q ≠ 0) :
    0 < corner x p q ∧ corner x p q < π := by
  rcases lt_or_gt_of_ne hd with h | h
  · have h' : 0 < determinant x q p := by rw [determinant_swap]; linarith
    simpa only [corner_comm x q p] using corner_strict x q p h'
  · exact corner_strict x p q h

/-- A nondegenerate native triangle remains nondegenerate after development
by a hyperbolic isometry. -/
theorem determinant_isometry_ne (g : ℍ ≃ᵢ ℍ) {x p q : ℍ} (hd : determinant x p q ≠ 0) :
    determinant (g x) (g p) (g q) ≠ 0 := by
  obtain ⟨hp, hq, _⟩ := determinant_vertices x p q hd
  have hc := corner_strict_unoriented hd
  have hfig := corner_isometry g hp hq
  have hpos : 0 < sin (corner (g x) (g p) (g q)) := by
    rw [hfig]
    exact sin_pos_of_pos_of_lt_pi hc.1 hc.2
  intro hdet
  rw [determinant_sin] at hdet
  have hsin := (mul_eq_zero.mp hdet).resolve_left
    (ne_of_gt (direction_factor_pos (g.injective.ne hp) (g.injective.ne hq)))
  have hcos := relative_cos (g x) (g p) (g q)
  have hturn := sin_sq_add_cos_sq (angle (g x) (g q) 0 - angle (g x) (g p) 0)
  rw [hsin, ← hcos] at hturn
  nlinarith only [hturn, sin_sq_add_cos_sq (corner (g x) (g p) (g q)), sq_pos_of_pos hpos]

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCornerIsometry
