/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.OuterArc
public import Bolza.R2EOctagonBelyiSide.RadialPairing

/-! The exact edge identifications on the closed sector. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SectorGluing

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (a u)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq)
open Bolza.R2EOctagonBelyiSide.OuterArc (outerArc_orbit_iff)
open Bolza.R2EOctagonBelyiSide.RadialPairing
open Bolza.R2EOctagonBelyiSide.SectorDistance (horizontal_bound)
open Bolza.R2EOctagonBelyiSide.SectorOrbit (innerSector_orbit_iff outerSide_halfTurn)
open Bolza.R2EOctagonBelyiSide.SectorVertices (side_endpoints vertex_modulusSq)
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open Bolza.R2EOctagonBelyiSide.Vertex (vertex)

local notation "V'" => ((h : ℍ ≃ᵢ ℍ) vertex)

/-- The identity and radial matching, together with the half-turn across the outer arc
and its compositions with a radial matching at an endpoint. -/
def gluing (z w : ℍ) : Prop :=
  paired z w ∨ (modulusSq z = u ^ 2 ∧ paired ((h : ℍ ≃ᵢ ℍ) z) w) ∨
    (modulusSq w = u ^ 2 ∧ paired ((h : ℍ ≃ᵢ ℍ) w) z)

private theorem noncorner_identification {z w : ℍ} (hz : z ∈ doubledSector) (hw : w ∈ doubledSector)
    (hc : ¬(z = vertex ∨ z = V')) (he : pTriangle z = pTriangle w) :
    paired z w ∨ (modulusSq z = u ^ 2 ∧ paired ((h : ℍ ≃ᵢ ℍ) z) w) := by
  rcases lt_or_eq_of_le hz.2 with hinner | hout
  · exact Or.inl ((paired_iff_power hz hw).mpr ((innerSector_orbit_iff hz hw hinner).mp he))
  · have habs : |a * (2 * z.re)| ≤ u ^ 2 - 1 := by
      simpa only [hout] using horizontal_bound hz
    have hstrict : |a * (2 * z.re)| < u ^ 2 - 1 :=
      lt_of_le_of_ne habs (fun h => hc (side_endpoints hout h))
    rcases (outerArc_orbit_iff hz hw hout hstrict).mp he with hr | hh
    · exact Or.inl ((paired_iff_power hz hw).mpr hr)
    · exact Or.inr ⟨hout, (paired_iff_power (outerSide_halfTurn hz hout).1 hw).mpr hh⟩

theorem sector_orbit_iff_gluing {z w : ℍ} (hz : z ∈ doubledSector) (hw : w ∈ doubledSector) :
    pTriangle z = pTriangle w ↔ gluing z w := by
  constructor
  · intro he
    by_cases hc : z = vertex ∨ z = V'
    · by_cases hd : w = vertex ∨ w = V'
      · rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr (Or.inl ⟨vertex_modulusSq, Or.inl rfl⟩)
        · exact Or.inr (Or.inr ⟨vertex_modulusSq, Or.inl rfl⟩)
        · exact Or.inl (Or.inl rfl)
      · rcases noncorner_identification hw hz hd he.symm with hr | hout
        · exact Or.inl (paired_symm hw hz hr)
        · exact Or.inr (Or.inr hout)
    · rcases noncorner_identification hz hw hc he with hr | hout
      · exact Or.inl hr
      · exact Or.inr (Or.inl hout)
  · rintro (hr | ⟨hout, hp⟩ | ⟨hout, hp⟩)
    · exact paired_projects hz hw hr
    · obtain ⟨hh, he⟩ := outerSide_halfTurn hz hout
      exact he.symm.trans (paired_projects hh hw hp)
    · obtain ⟨hh, he⟩ := outerSide_halfTurn hw hout
      exact (paired_projects hh hz hp).symm.trans he

end Bolza.R2EOctagonBelyiSide.SectorGluing
