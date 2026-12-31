/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftTiles
import Bolza.SpectralTrace.SigmaEllipticUnfoldIdentityMeasure
import Bolza.SpectralTrace.BolzaTriangleGeometryIndex
import Mathlib.Data.Fintype.BigOperators

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.OctagonTileVolume

open Set MeasureTheory
open scoped UpperHalfPlane Pointwise BigOperators
open SpectralTrace.BolzaTriangleGeometry (orientedFundamentalPolygon)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open SpectralTrace.BolzaTriangleGeometryQuotient (deckQuotient)
open SpectralTrace.BolzaTriangleGeometryIndex (deckQuotient_card)
open SpectralTrace.OrientedTriangleDomainAction (oriented_measurePreserving)
open SpectralTrace.SigmaEllipticUnfoldIdentityMeasure (polygon_volume)
open SpectralTrace.SigmaLiftTileSection (deckRepresentative)
open SpectralTrace.SigmaLiftTiles (tile surfaceDomain tile_measurable tile_aedisjoint)

local instance triangleAction : MulAction orientedGroup ℍ := ThinPartAmbientCharts.action orientedGroup

private theorem tile_volume (d : deckQuotient) :
    (volume : Measure ℍ) (tile d) = ENNReal.ofReal (Real.pi / 12) := by
  let e : ℍ ≃ᵢ ℍ := deckRepresentative d
  let P := orientedFundamentalPolygon
  have he : MeasurableEmbedding (e : ℍ → ℍ) := e.toHomeomorph.measurableEmbedding
  have hm : MeasurePreserving (e : ℍ → ℍ) volume volume :=
    oriented_measurePreserving (deckRepresentative d)
  calc
    (volume : Measure ℍ) (tile d) = volume (e '' P) := by rw [tile, ← image_smul] <;> rfl
    _ = (Measure.map e (volume : Measure ℍ)) (e '' P) :=
      congrArg (fun μ : Measure ℍ => μ (e '' P)) hm.map_eq.symm
    _ = volume P := by
      rw [he.map_apply, preimage_image_eq _ e.injective]
    _ = _ := polygon_volume

/-- The arithmetic deck group has 48 tiles of area π/12 in its domain. -/
theorem domain_volume :
    (volume : Measure ℍ) surfaceDomain = 48 * ENNReal.ofReal (Real.pi / 12) := by
  letI : Finite deckQuotient := Nat.finite_of_card_ne_zero (by
    rw [deckQuotient_card]
    exact Nat.succ_ne_zero 47)
  letI := Fintype.ofFinite deckQuotient
  have hcard : Fintype.card deckQuotient = 48 :=
    (Nat.card_eq_fintype_card (α := deckQuotient)).symm.trans deckQuotient_card
  rw [surfaceDomain, measure_iUnion₀ tile_aedisjoint
    (fun d => (tile_measurable d).nullMeasurableSet), tsum_fintype]
  simp only [tile_volume, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]

end Bolza.PaperSkeleton.BolzaFN.C7Theta.OctagonTileVolume
