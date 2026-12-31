/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftTiles
import Bolza.SpectralTrace.SigmaLiftTileCosets
import Bolza.SpectralTrace.BolzaTriangleGeometryIndex

/-! The union of one tile per deck class is a surface fundamental domain. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaLiftTileDomain

open MeasureTheory Set
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryQuotient (deckQuotient deckProjection)
open BolzaTriangleGeometryIndex (deckQuotient_card)
open OrientedTriangleDomainAction (oriented_isFundamentalDomain)
open R2EOctagonBelyiSide.Action (octagonGroup)
open ThinPartAmbientCharts (action)
open SigmaLiftTiles (tile surfaceDomain tile_measurable)
open SigmaLiftTileCosets (includeDeck exists_decomposition includeDeck_project includeDeck_injective)
open SigmaLiftTileSection (deckRepresentative deckRepresentative_project)
open scoped UpperHalfPlane Pointwise

local notation "F" => orientedFundamentalPolygon
local instance triangleAction : MulAction orientedGroup ℍ := action orientedGroup
local instance surfaceAction : MulAction octagonGroup ℍ := action octagonGroup

private theorem smul_surfaceDomain (g : octagonGroup) :
    g • surfaceDomain = ⋃ d : deckQuotient, (includeDeck g * deckRepresentative d) • F := by
  change includeDeck g • surfaceDomain = _
  simp only [surfaceDomain, smul_set_iUnion, tile, mul_smul]

private theorem surfaceDomain_covers :
    ∀ᵐ z : ℍ ∂volume, ∃ k : octagonGroup, k • z ∈ surfaceDomain := by
  filter_upwards [oriented_isFundamentalDomain.ae_covers] with z hz
  obtain ⟨g, hg⟩ := hz
  obtain ⟨k, d, hk⟩ := exists_decomposition g⁻¹
  have he : z = (includeDeck k * deckRepresentative d) • (g • z) := by
    rw [← hk, inv_smul_smul]
  refine ⟨k⁻¹, mem_iUnion.mpr ⟨d, ?_⟩⟩
  change (includeDeck k)⁻¹ • z ∈ deckRepresentative d • F
  rw [he, mul_smul, inv_smul_smul, ← image_smul]
  exact ⟨g • z, hg, rfl⟩

private theorem surfaceDomain_aedisjoint [Finite deckQuotient] :
    Pairwise (fun k l : octagonGroup =>
      AEDisjoint (volume : Measure ℍ) (k • surfaceDomain) (l • surfaceDomain)) := by
  intro k l hkl
  rw [smul_surfaceDomain, smul_surfaceDomain, AEDisjoint.iUnion_left_iff]
  intro d
  rw [AEDisjoint.iUnion_right_iff]
  intro e
  apply oriented_isFundamentalDomain.aedisjoint
  intro he
  have hde := congrArg deckProjection he
  simp only [map_mul, includeDeck_project, one_mul, deckRepresentative_project] at hde
  subst e
  exact hkl (includeDeck_injective (mul_right_cancel he))

theorem surfaceDomain_fundamental :
    IsFundamentalDomain octagonGroup surfaceDomain (volume : Measure ℍ) := by
  letI : Finite deckQuotient := Nat.finite_of_card_ne_zero (by rw [deckQuotient_card]; exact Nat.succ_ne_zero 47)
  exact ⟨(MeasurableSet.iUnion tile_measurable).nullMeasurableSet,
    surfaceDomain_covers, surfaceDomain_aedisjoint⟩

end Bolza.SpectralTrace.SigmaLiftTileDomain
