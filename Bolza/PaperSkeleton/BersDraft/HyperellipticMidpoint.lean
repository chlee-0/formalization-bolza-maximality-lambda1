/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Coordinates
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticMidpoint

open scoped UpperHalfPlane
open HyperbolicPolygons.Coordinates
open Real

private abbrev halfCosh (p q : ℍ) : ℝ := cosh (dist p q / 2)

private theorem cosh_dist_double (p q : ℍ) : cosh (dist p q) = 2 * halfCosh p q ^ 2 - 1 := by
  calc
    _ = cosh (2 * (dist p q / 2)) := congrArg cosh (by ring)
    _ = _ := by rw [cosh_two_mul, sinh_sq]; ring

private def midpointVector (p q : ℍ) : Vec :=
  (2 * halfCosh p q)⁻¹ • (coord p + coord q)

private theorem midpointVector_unit (p q : ℍ) :
    form (midpointVector p q) (midpointVector p q) = -1 := by
  have hc : halfCosh p q ≠ 0 := (cosh_pos _).ne'
  simp only [midpointVector, form_smul_left, form_smul_right, form_add_left, form_add_right,
    form_coord, dist_self, cosh_zero, dist_comm q p, cosh_dist_double p q]
  field_simp [hc] <;> ring

private theorem midpointVector_future (p q : ℍ) : 0 < (midpointVector p q).2.2 := by
  change 0 < (2 * halfCosh p q)⁻¹ * ((coord p).2.2 + (coord q).2.2)
  exact mul_pos (inv_pos.mpr (mul_pos two_pos (cosh_pos _)))
    (add_pos (coord_time_pos p) (coord_time_pos q))

/-- The normalized sum of two hyperboloid points. -/
@[no_expose] def midpoint (p q : ℍ) : ℍ :=
  point (midpointVector p q) (midpointVector_unit p q) (midpointVector_future p q)

theorem coord_midpoint (p q : ℍ) :
    coord (midpoint p q) = (2 * cosh (dist p q / 2))⁻¹ • (coord p + coord q) :=
  coord_point _ _ _

theorem midpoint_comm (p q : ℍ) : midpoint p q = midpoint q p := by
  apply coord_injective
  rw [coord_midpoint, coord_midpoint, dist_comm p q, add_comm (coord p) (coord q)]

theorem dist_midpoint_left (p q : ℍ) : dist (midpoint p q) p = dist p q / 2 := by
  have hc : halfCosh p q ≠ 0 := (cosh_pos _).ne'
  have hf : form (coord (midpoint p q)) (coord p) = -halfCosh p q := by
    rw [coord_midpoint, form_smul_left, form_add_left, form_coord_self, form_coord q p,
      dist_comm q p, cosh_dist_double]
    change (2 * halfCosh p q)⁻¹ * (-1 + -(2 * halfCosh p q ^ 2 - 1)) = -halfCosh p q
    field_simp [hc] <;> ring
  rw [form_coord] at hf
  exact cosh_strictMonoOn.injOn dist_nonneg (div_nonneg dist_nonneg two_pos.le) (neg_injective hf)

theorem dist_midpoint_right (p q : ℍ) : dist (midpoint p q) q = dist p q / 2 := by
  rw [midpoint_comm, dist_midpoint_left, dist_comm q p]

/-- The two half-distances characterize this midpoint in the native metric. -/
theorem eq_midpoint_of_dists {p q z : ℍ} (hp : dist z p = dist p q / 2)
    (hq : dist z q = dist p q / 2) : z = midpoint p q := by
  have hc : halfCosh p q ≠ 0 := (cosh_pos _).ne'
  have hf : form (coord z) (coord (midpoint p q)) = -1 := by
    rw [coord_midpoint, form_smul_right, form_add_right, form_coord, form_coord, hp, hq]
    change (2 * halfCosh p q)⁻¹ * (-halfCosh p q + -halfCosh p q) = -1
    field_simp [hc] <;> ring
  have he : -cosh (dist z (midpoint p q)) = -cosh 0 := by
    simpa only [form_coord, cosh_zero] using hf
  exact dist_eq_zero.mp (cosh_strictMonoOn.injOn dist_nonneg (le_refl _) (neg_injective he))

end Bolza.PaperSkeleton.BersDraft.HyperellipticMidpoint
