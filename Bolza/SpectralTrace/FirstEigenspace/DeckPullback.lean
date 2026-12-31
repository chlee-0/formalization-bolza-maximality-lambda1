/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.FirstEigenspace.MetricPullback
import Bolza.SpectralTrace.NativeDeckLiftVolume

/-! Transport along the geometric lift of an orientation-preserving deck map. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.FirstEigenspace.DeckPullback

open Bundle GluedCurve MeasureTheory Topology
open scoped ContDiff ENNReal Manifold UpperHalfPlane
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryQuotient (deckQuotient deckProjection octagonDeck)
open BolzaTriangleGeometryDeckAction (curveDeckAction curveDeckAction_projection)
open EigenRegularityNative (eigenspaceAt nativeVolume)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
attribute [local irreducible] LocalMaximalityCurveMetric.bundle

set_option backward.isDefEq.respectTransparency false in
theorem comp_mem_eigenspace {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
    (A : ThinPartAmbientL2.Cover (geometry B).group (geometry B).disjoint)
    (d : deckQuotient) (e : ℝ) (x : Lp ℝ 2 (nativeVolume (geometry B)))
    (hx : x ∈ eigenspaceAt (geometry B) A e) :
    Lp.compMeasurePreserving (curveDeckAction B d) (NativeDeckLiftVolume.deck_measurePreserving B d)
      x ∈ eigenspaceAt (geometry B) A e := by
  let G := geometry B
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective octagonDeck d
  let F := curveDeckAction B (deckProjection g)
  have hs := LocalMaximalityCurveDensityTransport.sourceCover_surjective
    G.group G.projection G.quotient G.projection_eq
  have hl (z : ℍ) : F (G.projection z) = G.projection ((g : ℍ ≃ᵢ ℍ) z) :=
    curveDeckAction_projection B g z
  let f := ThinPartSourceLiftSymmetry.diffeomorph G.projection G.localDiffeo hs F (g : ℍ ≃ᵢ ℍ) hl
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  have hm := ThinPartSourceLiftSymmetry.metric G.projection G.localDiffeo hs F (g : ℍ ≃ᵢ ℍ) hl hg
  have hmp := NativeDeckLiftVolume.deck_measurePreserving B (deckProjection g)
  exact MetricPullback.comp_mem_eigenspace G A f hm e x hmp hx

end Bolza.SpectralTrace.FirstEigenspace.DeckPullback
