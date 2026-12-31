/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperbolicPolygons.Hexagon
import Mathlib.Tactic.LinearCombination

@[expose] public section
set_option autoImplicit false

namespace Bolza.HighSystolePartnerHexagonDistance

open HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon Real
open scoped UpperHalfPlane

private theorem abs_transverse (L P : GeodesicLine) {p x : ℍ}
    (hpL : p ∈ L.carrier) (hpP : p ∈ P.carrier) (hxL : x ∈ L.carrier)
    (hLP : L.Perpendicular P) :
    |form P.outward (coord x)| = sinh (dist p x) := by
  have h := congrArg (fun v => form v v) (endpoint_expansion L P hpL hpP hxL hLP)
  have hpP' : form (coord p) P.outward = 0 := hpP
  have hPp : form P.outward (coord p) = 0 := (form_comm _ _).trans hpP'
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
    form_coord_self, P.unit, hpP', hPp, mul_zero, zero_add, add_zero, mul_one] at h
  apply (sq_eq_sq₀ (abs_nonneg _) (sinh_nonneg_iff.mpr dist_nonneg)).mp
  rw [sq_abs]
  nlinarith only [h, cosh_sq_sub_sinh_sq (dist p x)]

/-- The common perpendicular realizes the distance between its two
supporting cuff lines, including when the test points lie beyond the cuff sides. -/
theorem common_perpendicular_dist_le (L M P : GeodesicLine) {p q x y : ℍ}
    (hpL : p ∈ L.carrier) (hqM : q ∈ M.carrier)
    (hpP : p ∈ P.carrier) (hqP : q ∈ P.carrier)
    (hxL : x ∈ L.carrier) (hyM : y ∈ M.carrier)
    (hLP : L.Perpendicular P) (hMP : M.Perpendicular P) :
    dist p q ≤ dist x y := by
  let a := form P.outward (coord x)
  let b := form P.outward (coord y)
  let u := dist p x
  let v := dist q y
  let c := cosh (dist p q)
  have hap : |a| = sinh u := abs_transverse L P hpL hpP hxL hLP
  have hbp : |b| = sinh v := abs_transverse M P hqM hqP hyM hMP
  have hp : form (coord p) P.outward = 0 := hpP
  have hq : form P.outward (coord q) = 0 := (form_comm _ _).trans hqP
  have hpair := form_coord x y
  rw [endpoint_expansion L P hpL hpP hxL hLP, endpoint_expansion M P hqM hqP hyM hMP] at hpair
  simp only [form_add_left, form_add_right, form_smul_left, form_smul_right,
    hp, hq, P.unit, form_coord, mul_zero, zero_add, add_zero, mul_one, mul_neg] at hpair
  have he : cosh (dist x y) = cosh u * cosh v * c - a * b := by
    dsimp only [a, b, u, v, c]
    linear_combination hpair
  have hprod : a * b ≤ sinh u * sinh v := by
    rw [← hap, ← hbp, ← abs_mul]
    exact le_abs_self _
  have hc : 1 ≤ c := one_le_cosh _
  have huv : 0 ≤ sinh u * sinh v :=
    mul_nonneg (sinh_nonneg_iff.mpr dist_nonneg) (sinh_nonneg_iff.mpr dist_nonneg)
  have hsub : 1 ≤ cosh u * cosh v - sinh u * sinh v := by
    rw [← cosh_sub]
    exact one_le_cosh _
  apply (cosh_strictMonoOn.le_iff_le dist_nonneg dist_nonneg).mp
  change c ≤ cosh (dist x y)
  calc
    c ≤ c * (cosh u * cosh v - sinh u * sinh v) :=
      le_mul_of_one_le_right (cosh_pos _).le hsub
    _ ≤ cosh u * cosh v * c - sinh u * sinh v := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hc) huv]
    _ ≤ cosh (dist x y) := by rw [he]; exact sub_le_sub_left hprod _

/-- The side between the first two cuff sides is their common perpendicular. -/
theorem seam_le_dist (H : RightAngledHexagon) {x y : ℍ}
    (hx : x ∈ (H.line 0).carrier) (hy : y ∈ (H.line 2).carrier) :
    H.length 1 ≤ dist x y :=
  common_perpendicular_dist_le (H.line 0) (H.line 2) (H.line 1)
    (H.end_mem 0) (H.start_mem 2) (H.start_mem 1) (H.end_mem 1) hx hy
    (H.right_angle 0) ((form_comm _ _).trans (H.right_angle 1))

end Bolza.HighSystolePartnerHexagonDistance
