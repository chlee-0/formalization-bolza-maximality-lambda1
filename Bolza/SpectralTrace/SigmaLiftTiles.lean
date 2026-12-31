/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.OrientedTriangleDomainAction
import Bolza.SpectralTrace.OrientedTriangleDomainPolygon
import Bolza.SpectralTrace.SigmaLiftTileSection

/-! The finite-index fundamental domain made of translates of the oriented polygon. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaLiftTiles

open MeasureTheory Set
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryQuotient (deckQuotient deckProjection)
open OrientedTriangleDomainAction (oriented_isFundamentalDomain)
open OrientedTriangleDomainPolygon (oriented_measurableSet)
open SigmaLiftTileSection (deckRepresentative deckRepresentative_one deckRepresentative_project)
open ThinPartAmbientCharts (action)
open scoped UpperHalfPlane Pointwise BigOperators

local notation "F" => orientedFundamentalPolygon
local instance triangleAction : MulAction orientedGroup ℍ := action orientedGroup

def tile (d : deckQuotient) : Set ℍ := deckRepresentative d • F

def surfaceDomain : Set ℍ := ⋃ d : deckQuotient, tile d

theorem polygon_subset : F ⊆ surfaceDomain := by
  have h : tile 1 = F := by rw [tile, deckRepresentative_one, one_smul]
  rw [← h]
  exact subset_iUnion tile (1 : deckQuotient)

theorem tile_measurable (d : deckQuotient) : MeasurableSet (tile d) := by
  rw [tile, ← image_smul]
  exact ((deckRepresentative d : ℍ ≃ᵢ ℍ).toHomeomorph.measurableEmbedding).measurableSet_image'
    oriented_measurableSet

theorem tile_aedisjoint : Pairwise (fun d e => AEDisjoint (volume : Measure ℍ) (tile d) (tile e)) := by
  intro d e hde
  apply oriented_isFundamentalDomain.aedisjoint
  intro h
  apply hde
  simpa only [deckRepresentative_project] using congrArg deckProjection h

end Bolza.SpectralTrace.SigmaLiftTiles
