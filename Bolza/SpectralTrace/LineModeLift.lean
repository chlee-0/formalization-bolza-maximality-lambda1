/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenGradient
import Bolza.SpectralTrace.SigmaLiftEquivariance
import Bolza.SpectralTrace.SigmaExclusionVolume
import Bolza.SpectralTrace.EigenfunctionMultiplierDisk

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineModeLift

open GluedCurve MeasureTheory
open SigmaLiftBase (markedComparison)
open R2FMetricTransport (geometry)
open EigenRegularityNative (eigenspaceAt nativeVolume)
open EigenfunctionMultiplierDisk (upperCoordinates)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open BolzaTriangleGeometryQuotient (deckProjection)
open BolzaTriangleGeometryDeckAction (curveDeckAction curveDeckAction_projection)
open ThinPartAmbientCharts (action)
open scoped ContDiff UpperHalfPlane

local notation "B" => markedComparison
private abbrev G := geometry markedComparison

/-- A scalar native eigenfunction with an almost-everywhere forward deck
character lifts to a smooth mode with pointwise character equivariance. -/
theorem exists_smooth_character_lift
    (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {e : ℝ} {v : Lp ℝ 2 (nativeVolume G)} (hv : v ∈ eigenspaceAt G A e)
    (χ : orientedGroup →* ℝ)
    (hχ : ∀ γ : orientedGroup,
      (fun x => v (curveDeckAction B (deckProjection γ) x)) =ᵐ[nativeVolume G]
        fun x => χ γ * v x) :
    letI := action orientedGroup
    ∃ u : ℍ → ℂ,
      (u =ᵐ[(volume : Measure ℍ)] fun z => (v (G.projection z) : ℂ)) ∧
      ContDiffOn ℝ 2 (upperCoordinates u) UpperHalfPlane.upperHalfPlaneSet ∧
      (∀ z, TauCeti.UpperHalfPlane.hyperbolicLaplacian u z = (e : ℂ) * u z) ∧
      ∀ (γ : orientedGroup) (z : ℍ), u (γ • z) = (χ γ : ℂ) * u z := by
  letI := action orientedGroup
  obtain ⟨f, hf, hRep, _, he⟩ := EigenGradient.exists_smooth_lift G A hv
  let u (z : ℍ) : ℂ := f z
  have hSmooth : ContDiffOn ℝ 2 (upperCoordinates u) UpperHalfPlane.upperHalfPlaneSet :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hf.of_le (by simp))
  have hRepC : u =ᵐ[(volume : Measure ℍ)] fun z => (v (G.projection z) : ℂ) :=
    hRep.mono fun _ hz => congrArg Complex.ofReal hz
  have hu := EigenfunctionMultiplierDisk.continuous_of_coordinates hSmooth
  refine ⟨u, hRepC, hSmooth, he, fun γ => ?_⟩
  letI := SigmaExclusionVolume.hyperbolicVolume_isOpenPosMeasure
  have hm := OrientedTriangleDomainAction.oriented_measurePreserving γ
  have hAE : (fun z : ℍ => u (γ • z)) =ᵐ[volume] fun z => (χ γ : ℂ) * u z := by
    filter_upwards [hm.quasiMeasurePreserving.ae hRepC, hRepC,
      (SigmaLiftMeasure.projection_quasiMeasurePreserving B).ae (hχ γ)] with z hMove hHere hCharacter
    change u (γ • z) = (v (G.projection (γ • z)) : ℂ) at hMove
    change u z = (v (G.projection z) : ℂ) at hHere
    change v (curveDeckAction B (deckProjection γ) (G.projection z)) =
      χ γ * v (G.projection z) at hCharacter
    rw [hMove, hHere]
    change (v ((geometry B).projection ((γ : ℍ ≃ᵢ ℍ) z)) : ℂ) =
      (χ γ : ℂ) * (v ((geometry B).projection z) : ℂ)
    rw [← curveDeckAction_projection B γ z, hCharacter, Complex.ofReal_mul]
  have hLeft : Continuous (fun z : ℍ => u (γ • z)) := hu.comp (γ : ℍ ≃ᵢ ℍ).continuous
  exact congrFun ((hLeft.ae_eq_iff_eq volume (continuous_const.mul hu)).mp hAE)

set_option pp.fullNames true in
#print axioms exists_smooth_character_lift

end Bolza.SpectralTrace.LineModeLift
