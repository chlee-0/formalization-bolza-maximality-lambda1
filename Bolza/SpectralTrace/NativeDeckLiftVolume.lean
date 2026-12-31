/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction
public import Bolza.T3AxialBaseline
public import Bolza.ThinPartSourceLiftSymmetry

/-! The same native metric volume is preserved by every geometric deck map. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeDeckLiftVolume

open Topology GluedCurve MeasureTheory Bundle
open scoped UpperHalfPlane Manifold ContDiff
open Bolza.R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open Bolza.R2FMetricTransport (geometry)
open Bolza.R2FMetricTransport.Base (BiholomorphicComparison)
open Bolza.SpectralTrace.BolzaTriangleGeometryQuotient
open Bolza.SpectralTrace.BolzaTriangleGeometryDeckAction
open Bolza.SpectralTrace.BolzaTriangleGeometryCurveAction (curve_projection_surjective)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
attribute [local irreducible] LocalMaximalityCurveMetric.bundle

theorem deck_measurePreserving {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
    (a : deckQuotient) :
    let G := geometry B
    letI : RiemannianBundle (fun p : Space => TangentSpace 𝓘(ℝ, ThinPartFermi.Plane) p) :=
      LocalMaximalityModelMetric.bundle (gC := G.metric)
    MeasurePreserving (curveDeckAction B a : Space → Space)
      (ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient)
      (ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient) := by
  let G := geometry B
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective octagonDeck a
  have hs : Function.Surjective G.projection :=
    curve_projection_surjective (G := G) B.homeomorph (fun _ => rfl)
  let F := curveDeckAction B (deckProjection g)
  have hl (z : ℍ) : F (G.projection z) = G.projection ((g : ℍ ≃ᵢ ℍ) z) :=
    curveDeckAction_projection B g z
  have hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  let f := ThinPartSourceLiftSymmetry.diffeomorph G.projection G.localDiffeo hs F (g : ℍ ≃ᵢ ℍ) hl
  exact ThinPartSourceSymmetry.measurePreserving G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo hg f
    (ThinPartSourceLiftSymmetry.metric G.projection G.localDiffeo hs F (g : ℍ ≃ᵢ ℍ) hl hg)

end Bolza.SpectralTrace.NativeDeckLiftVolume
