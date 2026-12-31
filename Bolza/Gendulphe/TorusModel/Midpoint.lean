/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Hexagon

@[expose] public section
noncomputable section

namespace Bolza.Gendulphe.TorusModel.Midpoint
open scoped UpperHalfPlane
open HyperbolicPolygons.Coordinates Real
open ThinPartNativeHalfspaces (coordinates)

private theorem cosh_add_one (d : ℝ) : cosh d + 1 = 2 * cosh (d / 2) ^ 2 := by
  conv_lhs => rw [show d = d / 2 + d / 2 by ring, cosh_add]
  nlinarith only [cosh_sq_sub_sinh_sq (d / 2)]

private def midpointVector (u v : ℍ) : Vec :=
  (2 * cosh (dist u v / 2))⁻¹ • (coord u + coord v)

private theorem midpointVector_unit (u v : ℍ) :
    form (midpointVector u v) (midpointVector u v) = -1 := by
  have hd : 2 * cosh (dist u v / 2) ≠ 0 := (mul_pos zero_lt_two (cosh_pos _)).ne'
  simp only [midpointVector, form_smul_left, form_smul_right, form_add_left,
    form_add_right, form_coord_self, form_coord u v, form_coord v u, dist_comm v u]
  field_simp [hd] <;> nlinarith only [cosh_add_one (dist u v)]

private theorem midpointVector_future (u v : ℍ) : 0 < (midpointVector u v).2.2 := by
  change 0 < (2 * cosh (dist u v / 2))⁻¹ * ((coord u).2.2 + (coord v).2.2)
  exact mul_pos (inv_pos.mpr (mul_pos zero_lt_two (cosh_pos _)))
    (add_pos (coord_time_pos u) (coord_time_pos v))

/-- The native hyperbolic midpoint, represented by the normalized Lorentz sum. -/
@[no_expose] def midpoint (u v : ℍ) : ℍ :=
  point (midpointVector u v) (midpointVector_unit u v) (midpointVector_future u v)

private theorem coord_midpoint (u v : ℍ) : coord (midpoint u v) = midpointVector u v := by
  unfold midpoint
  exact coord_point _ _ _

theorem form_midpoint (u v : ℍ) (n : Vec) :
    form (coord (midpoint u v)) n =
      (form (coord u) n + form (coord v) n) / (2 * cosh (dist u v / 2)) := by
  rw [coord_midpoint, midpointVector, form_smul_left, form_add_left]
  exact inv_mul_eq_div _ _

private theorem midpoint_symm (u v : ℍ) : midpoint u v = midpoint v u := by
  apply coord_injective
  simp only [coord_midpoint, midpointVector]
  rw [dist_comm v u, add_comm (coord v) (coord u)]

private theorem dist_midpoint_left (u v : ℍ) : dist (midpoint u v) u = dist u v / 2 := by
  apply cosh_strictMonoOn.injOn dist_nonneg (div_nonneg dist_nonneg zero_le_two)
  have h := form_midpoint u v (coord u)
  rw [form_coord (midpoint u v) u, form_coord_self, form_coord v u, dist_comm v u] at h
  have hd : 2 * cosh (dist u v / 2) ≠ 0 := (mul_pos zero_lt_two (cosh_pos _)).ne'
  have he := (eq_div_iff hd).1 h
  apply mul_right_cancel₀ hd
  linear_combination -he + cosh_add_one (dist u v)

theorem midpoint_distances (u v : ℍ) :
    dist (midpoint u v) u = dist u v / 2 ∧ dist (midpoint u v) v = dist u v / 2 := by
  exact ⟨dist_midpoint_left u v,
    (congrArg (fun p => dist p v) (midpoint_symm u v)).trans
      ((dist_midpoint_left v u).trans (by rw [dist_comm v u]))⟩

private theorem coord_time_diff (z : ℍ) : (coord z).2.2 - (coord z).2.1 = 1 / z.im := by
  dsimp [coord]
  field_simp [z.im_ne_zero]
  <;> ring

private theorem coord_time_sum (z : ℍ) :
    (coord z).2.2 + (coord z).2.1 = (z.re ^ 2 + z.im ^ 2) / z.im := by
  dsimp [coord]
  field_simp [z.im_ne_zero]
  <;> ring

/-- In the affine spoke coordinates the native midpoint is a strictly interior
convex combination, with weights determined by the heights of the endpoints. -/
theorem midpoint_affine (u v : ℍ) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      coordinates (midpoint u v) = (1 - t) • coordinates u + t • coordinates v := by
  let p := midpoint u v
  let k : ℝ := (2 * cosh (dist u v / 2))⁻¹
  have hsum : 0 < u.im + v.im := add_pos u.im_pos v.im_pos
  have hp : coord p = k • (coord u + coord v) := coord_midpoint u v
  have htime := congrArg (fun w : Vec => w.2.2 - w.2.1) hp
  change (coord p).2.2 - (coord p).2.1 =
    k * ((coord u).2.2 + (coord v).2.2) - k * ((coord u).2.1 + (coord v).2.1) at htime
  have htime' : 1 / p.im = k * (1 / u.im + 1 / v.im) := by
    rw [← coord_time_diff p, ← coord_time_diff u, ← coord_time_diff v, htime]
    ring
  have hw : k * p.im = u.im * v.im / (u.im + v.im) := by
    apply (eq_div_iff hsum.ne').2
    have hscale : (1 / u.im + 1 / v.im) * (u.im * v.im) = u.im + v.im := by
      field_simp [u.im_ne_zero, v.im_ne_zero] <;> ring
    calc
      (k * p.im) * (u.im + v.im) =
          ((k * (1 / u.im + 1 / v.im)) * p.im) * (u.im * v.im) := by rw [← hscale]; ring
      _ = u.im * v.im := by rw [← htime', div_mul_cancel₀ _ p.im_ne_zero, one_mul]
  let t : ℝ := u.im / (u.im + v.im)
  refine ⟨t, div_pos u.im_pos hsum, (div_lt_one hsum).2 (by linarith [v.im_pos]), ?_⟩
  have combine (f : ℍ → ℝ) (hf : f p / p.im = k * (f u / u.im + f v / v.im)) :
      f p = (1 - t) * f u + t * f v := calc
    f p = (f p / p.im) * p.im := (div_mul_cancel₀ _ p.im_ne_zero).symm
    _ = (k * p.im) * (f u / u.im + f v / v.im) := by rw [hf]; ring
    _ = (1 - t) * f u + t * f v := by
      rw [hw]
      dsimp only [t]
      field_simp [u.im_ne_zero, v.im_ne_zero, hsum.ne'] <;> ring
  apply Prod.ext
  · exact combine (fun z => z.re) (congrArg Prod.fst hp)
  · apply combine (fun z => z.re ^ 2 + z.im ^ 2)
    have h := congrArg (fun w : Vec => w.2.2 + w.2.1) hp
    change (coord p).2.2 + (coord p).2.1 =
      k * ((coord u).2.2 + (coord v).2.2) + k * ((coord u).2.1 + (coord v).2.1) at h
    rw [← coord_time_sum p, ← coord_time_sum u, ← coord_time_sum v, h]
    ring

end Bolza.Gendulphe.TorusModel.Midpoint
