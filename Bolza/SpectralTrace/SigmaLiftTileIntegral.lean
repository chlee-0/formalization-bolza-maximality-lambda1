/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaLiftTiles
import Bolza.SpectralTrace.BolzaTriangleGeometryIndex
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integration of an invariant function over the finite union of orbifold tiles. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaLiftTileIntegral

open MeasureTheory
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryQuotient (deckQuotient)
open BolzaTriangleGeometryIndex (deckQuotient_card)
open OrientedTriangleDomainAction (oriented_measurePreserving)
open ThinPartAmbientCharts (action)
open SigmaLiftTiles (tile surfaceDomain tile_measurable tile_aedisjoint)
open SigmaLiftTileSection (deckRepresentative)
open scoped UpperHalfPlane Pointwise BigOperators

local notation "F" => orientedFundamentalPolygon
local instance triangleAction : MulAction orientedGroup ℍ := action orientedGroup

private theorem integral_tile (f : ℍ → ℝ) (d : deckQuotient)
    (hinv : (fun z => f (deckRepresentative d • z)) =ᵐ[volume] f) :
    (∫ z in tile d, f z) = ∫ z in F, f z := by
  rw [tile, ← Set.image_smul]
  calc
    _ = ∫ z in F, f (deckRepresentative d • z) :=
      (oriented_measurePreserving (deckRepresentative d)).setIntegral_image_emb
        ((deckRepresentative d : ℍ ≃ᵢ ℍ).toHomeomorph.measurableEmbedding) f F
    _ = _ := integral_congr_ae (hinv.filter_mono
      (Measure.restrict_le_self.absolutelyContinuous.ae_le))

/-- Integration over the surface domain counts one copy per deck quotient element. -/
theorem integral_surfaceDomain (f : ℍ → ℝ) (hf : IntegrableOn f surfaceDomain)
    (hinv : ∀ γ : orientedGroup, (fun z => f (γ • z)) =ᵐ[volume] f) :
    (∫ z in surfaceDomain, f z) = 48 * ∫ z in F, f z := by
  letI : Finite deckQuotient := Nat.finite_of_card_ne_zero (by
    rw [deckQuotient_card]
    exact Nat.succ_ne_zero 47)
  letI := Fintype.ofFinite deckQuotient
  have ht (d : deckQuotient) := integral_tile f d (hinv (deckRepresentative d))
  have hcard : Fintype.card deckQuotient = 48 :=
    (Nat.card_eq_fintype_card (α := deckQuotient)).symm.trans deckQuotient_card
  calc
    _ = ∑' d, ∫ z in tile d, f z :=
      integral_iUnion_ae (fun d => (tile_measurable d).nullMeasurableSet) tile_aedisjoint hf
    _ = ∑ d, ∫ z in tile d, f z := tsum_fintype _
    _ = _ := by
      simp only [ht, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, Nat.cast_ofNat]

end Bolza.SpectralTrace.SigmaLiftTileIntegral
