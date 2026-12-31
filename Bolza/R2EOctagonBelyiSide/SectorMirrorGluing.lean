/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.SectorGluing
public import Bolza.R2EOctagonBelyiSide.SectorReflection

/-! Two points of the closed sector agree downstairs precisely when they
are equal or are reflections of each other on the sector boundary. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.SectorMirrorGluing

open scoped UpperHalfPlane
open Bolza.R2AOctagonGenerators.MatrixBase (u)
open Bolza.R2EOctagonBelyiSide.Action
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq)
open Bolza.R2EOctagonBelyiSide.RadialPairing (paired)
open Bolza.R2EOctagonBelyiSide.SectorGluing (sector_orbit_iff_gluing)
open Bolza.R2EOctagonBelyiSide.SectorReflection
open Bolza.R2EOctagonBelyiSide.TriangleSector (doubledSector)
open ThinPartEmbeddedCollar (ambientProjection_eq_iff)

local notation "X(" z ")" => 2 * UpperHalfPlane.re z
local notation "Y(" z ")" => modulusSq z - 1
local notation "b" => Real.sqrt 2 - 1

def boundary (z : ℍ) : Prop := |X(z)| = b * Y(z) ∨ modulusSq z = u ^ 2

private theorem paired_eq_or_ray {z w : ℍ} (hz : z ∈ doubledSector) (hp : paired z w) :
    z = w ∨ (|X(z)| = b * Y(z) ∧ mirror z = w) := by
  have hb : 0 ≤ b * Y(z) := (abs_nonneg _).trans hz.1
  rcases hp with he | ⟨hx, he⟩ | ⟨hx, he⟩
  · exact Or.inl he
  · exact Or.inr ⟨by rw [hx, abs_of_nonneg hb], (positiveRay_eq_mirror hx).symm.trans he⟩
  · exact Or.inr ⟨by rw [hx, abs_neg, abs_of_nonneg hb], (negativeRay_eq_mirror hx).symm.trans he⟩

private theorem outer_then_radial {z w : ℍ} (hz : z ∈ doubledSector) (hside : modulusSq z = u ^ 2)
    (hp : paired ((h : ℍ ≃ᵢ ℍ) z) w) :
    z = w ∨ mirror z = w := by
  rw [halfTurn_eq_mirror hside] at hp
  rcases paired_eq_or_ray (mirror_mem_sector hz) hp with he | ⟨_, he⟩
  · exact Or.inr he
  · exact Or.inl ((mirror_mirror z).symm.trans he)

theorem sector_orbit_iff_mirror {z w : ℍ} (hz : z ∈ doubledSector) (hw : w ∈ doubledSector) :
    pTriangle z = pTriangle w ↔ z = w ∨ (boundary z ∧ mirror z = w) := by
  constructor
  · intro he
    rcases (sector_orbit_iff_gluing hz hw).mp he with hp | ⟨hside, hp⟩ | ⟨hside, hp⟩
    · rcases paired_eq_or_ray hz hp with he | ⟨hr, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨Or.inl hr, he⟩
    · rcases outer_then_radial hz hside hp with he | he
      · exact Or.inl he
      · exact Or.inr ⟨Or.inr hside, he⟩
    · rcases outer_then_radial hw hside hp with he | he
      · exact Or.inl he.symm
      · refine Or.inr ⟨Or.inr ?_, ?_⟩
        · rw [← he, mirror_modulusSq]
          exact hside
        · rw [← he, mirror_mirror]
  · rintro (rfl | ⟨hb, he⟩)
    · rfl
    · apply (ambientProjection_eq_iff triangleGroup z w).mpr
      rcases hb with hrad | hside
      · rcases le_total 0 X(z) with hp | hn
        · rw [abs_of_nonneg hp] at hrad
          exact ⟨r, (positiveRay_eq_mirror hrad).trans he⟩
        · rw [abs_of_nonpos hn] at hrad
          exact ⟨r⁻¹, (negativeRay_eq_mirror (neg_eq_iff_eq_neg.mp hrad)).trans he⟩
      · exact ⟨h, (halfTurn_eq_mirror hside).trans he⟩

end Bolza.R2EOctagonBelyiSide.SectorMirrorGluing
