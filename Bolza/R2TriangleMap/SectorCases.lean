/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.EdgeSides
public import Bolza.R2ConformalSphere.ThreeCorners
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Every ordinary quotient point is represented by an interior or a single open edge. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.SectorCases

open Set
open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a u)
open Bolza.R2ConformalSphere.ThreeCorners (corners)
open Bolza.R2EOctagonBelyiSide.Action (TriangleQuotient pTriangle triangleGroup h)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq vertical_re vertical_im)
open Bolza.R2EOctagonBelyiSide.ConeExhaustion (point_eq_center)
open Bolza.R2EOctagonBelyiSide.SectorMirrorGluing (boundary sector_orbit_iff_mirror)
open Bolza.R2EOctagonBelyiSide.SectorReflection
open Bolza.R2EOctagonBelyiSide.SectorVertices (point_eq_of_modulusSq_re side_endpoints)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector doubledSector_surjects)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex)
open Bolza.R2TriangleMap.EdgeSides
open Bolza.R2TriangleMap.HalfSector (positiveHalf)
open Bolza.R2TriangleMap.PlanarDomain (openTriangle)
open Bolza.ThinPartEmbeddedCollar (ambientProjection_eq_iff)

def OnAxis (z : positiveHalf) : Prop := (z : ℍ).re = 0 ∧ 0 < radial z ∧ 0 < outer z

def OnRadial (z : positiveHalf) : Prop := 0 < (z : ℍ).re ∧ radial z = 0 ∧ 0 < outer z

def OnOuter (z : positiveHalf) : Prop := 0 < (z : ℍ).re ∧ 0 < radial z ∧ outer z = 0

private theorem corner_axis_radial (z : positiveHalf) (hx : (z : ℍ).re = 0)
    (hr : radial z = 0) : pTriangle z ∈ corners := by
  have hb : Real.sqrt 2 - 1 ≠ 0 := by
    intro hb
    have he := a_mul_radial_factor
    rw [hb, mul_zero] at he
    exact zero_ne_one he
  have hm : modulusSq z = 1 := by
    have he : (Real.sqrt 2 - 1) * (modulusSq z - 1) = 0 := by
      simpa only [hx, mul_zero] using radial_eq hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left hb)
  have he : (z : ℍ) = R2EOctagonBelyiSide.Points.center := point_eq_center z.property.1 hm
  rw [he]
  exact mem_insert _ _

private theorem corner_axis_outer (z : positiveHalf) (hx : (z : ℍ).re = 0)
    (ho : outer z = 0) : pTriangle z ∈ corners := by
  let m := R2EOctagonBelyiSide.Points.midpoint
  have hm : modulusSq m = u ^ 2 := by
    change modulusSq R2EOctagonBelyiSide.Points.midpoint = u ^ 2
    rw [modulusSq_eq, R2EOctagonBelyiSide.Points.midpoint, vertical_re, vertical_im]
    simp
  have hre : (z : ℍ).re = m.re := hx.trans (vertical_re _ _).symm
  have he : (z : ℍ) = m := point_eq_of_modulusSq_re ((outer_eq ho).trans hm.symm) hre
  rw [he]
  simp [corners, m]

private theorem corner_radial_outer (z : positiveHalf) (hr : radial z = 0)
    (ho : outer z = 0) : pTriangle z ∈ corners := by
  have hm : modulusSq z = u ^ 2 := outer_eq ho
  have ha : 0 ≤ a := by unfold a; positivity
  have hh : |a * (2 * (z : ℍ).re)| = u ^ 2 - 1 := by
    rw [abs_of_nonneg (mul_nonneg ha (mul_nonneg (by norm_num) z.property.2)),
      ← radial_eq hr, ← mul_assoc, a_mul_radial_factor, one_mul, hm]
  rcases side_endpoints hm hh with he | he
  · have hz : (z : ℍ) = vertex := he
    rw [hz]
    simp [corners]
  · have hp : pTriangle vertex = pTriangle z :=
      (ambientProjection_eq_iff triangleGroup _ _).mpr ⟨h, he.symm⟩
    rw [← hp]
    simp [corners]

private theorem positive_cases (z : positiveHalf) (hc : pTriangle z ∉ corners) :
    ((z : ℍ) : ℂ) ∈ openTriangle ∨ OnAxis z ∨ OnRadial z ∨ OnOuter z := by
  have hx : 0 ≤ (z : ℍ).re := z.property.2
  rcases lt_or_eq_of_le hx with hx | hx
  · rcases lt_or_eq_of_le (radial_nonneg z) with hr | hr
    · rcases lt_or_eq_of_le (outer_nonneg z) with ho | ho
      · exact Or.inl (openTriangle_of_pos hx hr ho)
      · exact Or.inr (Or.inr (Or.inr ⟨hx, hr, ho.symm⟩))
    · rcases lt_or_eq_of_le (outer_nonneg z) with ho | ho
      · exact Or.inr (Or.inr (Or.inl ⟨hx, hr.symm, ho⟩))
      · exact (hc (corner_radial_outer z hr.symm ho.symm)).elim
  · have hr : 0 < radial z :=
      lt_of_le_of_ne (radial_nonneg z) (fun he => hc (corner_axis_radial z hx.symm he.symm))
    have ho : 0 < outer z :=
      lt_of_le_of_ne (outer_nonneg z) (fun he => hc (corner_axis_outer z hx.symm he.symm))
    exact Or.inr (Or.inl ⟨hx.symm, hr, ho⟩)

theorem representatives (q : TriangleQuotient) (hq : q ∉ corners) :
    (∃ z : ℍ, pTriangle z = q ∧ (mirror z : ℂ) ∈ openTriangle) ∨
    ∃ z : positiveHalf, pTriangle z = q ∧
      (((z : ℍ) : ℂ) ∈ openTriangle ∨ OnAxis z ∨ OnRadial z ∨ OnOuter z) := by
  obtain ⟨w, hw, hq'⟩ := doubledSector_surjects (mem_univ q)
  by_cases hx : 0 ≤ w.re
  · let z : positiveHalf := ⟨w, hw, hx⟩
    have hn : pTriangle z ∉ corners := by rwa [show pTriangle z = q from hq']
    exact Or.inr ⟨z, hq', positive_cases z hn⟩
  · let z : positiveHalf := ⟨mirror w, mirror_mem_sector hw, by
      change 0 ≤ (mirror w).re
      rw [mirror_re]
      exact neg_nonneg.mpr (le_of_not_ge hx)⟩
    by_cases hb : boundary w
    · have he : pTriangle z = q :=
        ((sector_orbit_iff_mirror hw z.property.1).mpr (Or.inr ⟨hb, rfl⟩)).symm.trans hq'
      have hn : pTriangle z ∉ corners := by rwa [he]
      exact Or.inr ⟨z, he, positive_cases z hn⟩
    · have ha : 0 < (z : ℍ).re := by
        change 0 < (mirror w).re
        rw [mirror_re]
        exact neg_pos.mpr (lt_of_not_ge hx)
      have hr : 0 < radial z := by
        apply lt_of_le_of_ne (radial_nonneg z)
        intro he
        have hz : boundary (mirror w) := boundary_of_radial_zero ha.le he.symm
        apply hb
        simpa only [boundary, mirror_re, mul_neg, abs_neg, mirror_modulusSq] using hz
      have ho : 0 < outer z := by
        apply lt_of_le_of_ne (outer_nonneg z)
        intro he
        have he' : modulusSq (mirror w) = u ^ 2 := outer_eq he.symm
        exact hb (Or.inr (by simpa only [mirror_modulusSq] using he'))
      exact Or.inl ⟨w, hq', openTriangle_of_pos ha hr ho⟩

end Bolza.R2TriangleMap.SectorCases
