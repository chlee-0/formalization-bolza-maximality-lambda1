/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaEllipticUnfoldFibers
import Bolza.SpectralTrace.SigmaCapClassesIntegrability
import Bolza.SpectralTrace.SigmaCapClassesSupport
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! The displacement profile on translates of the doubled chamber. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaEllipticUnfoldTiles

open MeasureTheory Set
open scoped UpperHalfPlane Pointwise
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open OrientedTriangleDomainAction
open OrientedTriangleDomainPolygon (oriented_measurableSet)
open SigmaCapClasses (shortMotions mem_shortMotions)
open SigmaCapClassesProfile (k₂)
open SigmaCapClassesIntegrability (integrable_displacement)
open SigmaCapClassesSupport (k₂_cut)
open SigmaEllipticUnfoldFibers
open ThinPartAmbientCharts (action)

local instance orientedAction : MulAction orientedGroup ℍ := action orientedGroup
local instance orientedIsometric : IsIsometricSMul orientedGroup ℍ := oriented_isometricSMul
local notation "F" => orientedFundamentalPolygon

def displacement (r : orientedGroup) (z : ℍ) : ℂ := k₂ (dist z (r • z))

theorem displacement_smul (r g : orientedGroup) (z : ℍ) :
    displacement r (g • z) = displacement (g⁻¹ * r * g) z := by
  unfold displacement
  apply congrArg k₂
  calc
    dist (g • z) (r • (g • z)) =
        dist (g⁻¹ • (g • z)) (g⁻¹ • (r • (g • z))) := (dist_smul _ _ _).symm
    _ = _ := by rw [inv_smul_smul, mul_smul, mul_smul]

theorem measurableSet_translate (g : orientedGroup) : MeasurableSet (g • F) := by
  rw [← image_smul]
  exact (g : ℍ ≃ᵢ ℍ).toHomeomorph.measurableEmbedding.measurableSet_image' oriented_measurableSet

theorem integrableOn_translate (r g : orientedGroup) :
    IntegrableOn (displacement r) (g • F) := by
  rw [← image_smul]
  refine ((oriented_measurePreserving g).integrableOn_image
    (g : ℍ ≃ᵢ ℍ).toHomeomorph.measurableEmbedding).mpr ?_
  change IntegrableOn (fun z => displacement r (g • z)) F
  simp_rw [displacement_smul]
  unfold displacement
  exact integrable_displacement (g⁻¹ * r * g)

theorem integral_translate (r g : orientedGroup) :
    (∫ z in g • F, displacement r z) = ∫ z in F, displacement (g⁻¹ * r * g) z := by
  rw [← image_smul]
  calc
    _ = ∫ z in F, displacement r (g • z) :=
      (oriented_measurePreserving g).setIntegral_image_emb
        (g : ℍ ≃ᵢ ℍ).toHomeomorph.measurableEmbedding (displacement r) F
    _ = _ := by simp only [displacement_smul]

private theorem conjugate_mem_shortMotions (r g : orientedGroup) {z : ℍ} (hz : z ∈ F)
    (h : displacement r (g • z) ≠ 0) : g⁻¹ * r * g ∈ shortMotions := by
  rw [displacement_smul] at h
  refine (mem_shortMotions _).mpr ⟨z, hz, le_of_not_gt ?_⟩
  intro hgt
  apply h
  apply k₂_cut
  rwa [abs_of_nonneg dist_nonneg]

/-- All translates outside the short conjugate cosets contribute zero. -/
theorem ae_eq_zero_outside_tiles (r : orientedGroup) :
    ∀ᵐ z : ℍ ∂volume,
      z ∉ (⋃ p : shortClass r × Subgroup.centralizer ({r} : Set orientedGroup),
        tileIndex r p • F) → displacement r z = 0 := by
  filter_upwards [oriented_isFundamentalDomain.ae_covers] with z hz hout
  by_contra hne
  obtain ⟨g, hg⟩ := hz
  have hgz : g⁻¹ • (g • z) = z := inv_smul_smul g z
  have hne' : displacement r (g⁻¹ • (g • z)) ≠ 0 := by rwa [hgz]
  have hg' := conjugate_mem_shortMotions r g⁻¹ hg hne'
  obtain ⟨p, hp⟩ := exists_tileIndex r g⁻¹ hg'
  apply hout
  refine mem_iUnion.mpr ⟨p, ?_⟩
  rw [hp, ← image_smul]
  exact ⟨g • z, hg, hgz⟩

/-- Global integrability from the finitely many translates over short conjugates. -/
theorem integrable_of_finite_centralizer (r : orientedGroup)
    [Finite (Subgroup.centralizer ({r} : Set orientedGroup))] :
    Integrable (displacement r) := by
  classical
  let S : Set ℍ := ⋃ p : shortClass r × Subgroup.centralizer ({r} : Set orientedGroup),
    tileIndex r p • F
  have hS : MeasurableSet S := MeasurableSet.iUnion (fun p => measurableSet_translate (tileIndex r p))
  have hint : IntegrableOn (displacement r) S :=
    integrableOn_finite_iUnion.mpr (fun p => integrableOn_translate r (tileIndex r p))
  apply ((integrable_indicator_iff hS).mpr hint).congr
  filter_upwards [ae_eq_zero_outside_tiles r] with z hz
  by_cases hmem : z ∈ S
  · rw [indicator_of_mem hmem]
  · rw [indicator_of_notMem hmem, hz hmem]

end Bolza.SpectralTrace.SigmaEllipticUnfoldTiles
