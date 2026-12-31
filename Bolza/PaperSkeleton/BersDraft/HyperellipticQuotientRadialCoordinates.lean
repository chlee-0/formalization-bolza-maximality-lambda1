/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientBranchAngle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRadialCoordinates

open HyperbolicPolygons.Coordinates HyperellipticQuotientBranchAngle Real
open scoped UpperHalfPlane

theorem coord_eq_radial (z w : ℍ) (hw : w ≠ z) :
    coord w = cosh (dist z w) • coord z + sinh (dist z w) • radialDirection z w := by
  have hs : sinh (dist z w) ≠ 0 := (sinh_pos_iff.mpr (dist_pos.mpr hw.symm)).ne'
  unfold radialDirection
  rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  abel

/-- A point off the centre is determined by its distance and radial
direction in the native half-plane. -/
theorem eq_of_dist_and_radialDirection {z u v : ℍ} (hu : u ≠ z) (hv : v ≠ z)
    (hd : dist z u = dist z v) (hr : radialDirection z u = radialDirection z v) : u = v := by
  apply coord_injective
  rw [coord_eq_radial z u hu, coord_eq_radial z v hv, hd, hr]

/-- Equality in the native triangle inequality makes the two unit
directions at the splice pair to minus one. -/
theorem radial_pairing_of_dist_add {z u v : ℍ} (hu : u ≠ z) (hv : v ≠ z)
    (hd : dist u v = dist z u + dist z v) :
    form (radialDirection z u) (radialDirection z v) = -1 := by
  let a := dist z u
  let b := dist z v
  have ha : sinh a ≠ 0 := (sinh_pos_iff.mpr (dist_pos.mpr hu.symm)).ne'
  have hb : sinh b ≠ 0 := (sinh_pos_iff.mpr (dist_pos.mpr hv.symm)).ne'
  have huz : form (coord u) (coord z) = -cosh a := (form_comm _ _).trans (form_coord z u)
  have hzv : form (coord z) (coord v) = -cosh b := form_coord z v
  have huv : form (coord u) (coord v) = -(cosh a * cosh b + sinh a * sinh b) := by
    rw [form_coord, hd, cosh_add]
  have he : form (coord u - cosh a • coord z) (coord v - cosh b • coord z) =
      -(sinh a * sinh b) := by
    simp only [form_sub_left, form_sub_right, form_smul_left, form_smul_right,
      huz, hzv, huv, form_coord_self]
    ring
  change form ((sinh a)⁻¹ • (coord u - cosh a • coord z))
    ((sinh b)⁻¹ • (coord v - cosh b • coord z)) = -1
  rw [form_smul_left, form_smul_right, he]
  field_simp [ha, hb] <;> ring

end Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientRadialCoordinates
