/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.NativeOctahedralRowsRepresentation
public import Bolza.SpectralTrace.NativeDeckLiftKernel
public import Bolza.SpectralTrace.NativeDeckLiftVolume
public import Bolza.SpectralTrace.NativeSectorEquivariance

/-! The native rotation sector lands in the actual rotation isotypic span. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.NativeOctahedralRows

open GluedCurve Bundle
open scoped ENNReal Manifold ContDiff
open R2EOctagonBelyiSide.NormalizedMap (Normalization octagonQuotient)
open R2FMetricTransport (geometry)
open R2FMetricTransport.Base (BiholomorphicComparison)
open BolzaTriangleGeometryIndex (reduceDeck)
open BolzaTriangleGeometryDeckAction (curveDeckAction)
open NativeOctahedralRowsRepresentation (rho hgen hqrow)
open NativeSectorEquivarianceIntertwiner (intertwinerSpan)
open NativeSectorEquivarianceL2 (inversePullback)
open NativeDeckLiftVolume (deck_measurePreserving)

attribute [local irreducible] LocalMaximalityCurveMetric.bundle
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable {N : Normalization} (B : BiholomorphicComparison (octagonQuotient N))
variable (A : ThinPartAmbientL2.Cover (geometry B).group (geometry B).disjoint)

set_option backward.isDefEq.respectTransparency false in
/-- On the BiholomorphicComparison geometry the deck action, the rotation
representation, and the metric bundle are all fixed by the geometric data. -/
theorem rhoSector_le_isotypic_of_geometry :
    let G := geometry B
    let HG := LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback
    letI : RiemannianBundle (fun p : Space => TangentSpace P p) :=
      LocalMaximalityModelMetric.bundle (gC := G.metric)
    letI : IsContMDiffRiemannianBundle P ω ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
      ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo HG
        (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group
          G.projection G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    let vol := ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
    let val := LocalMaximalitySourceRayleigh.valueLinear G.group G.disjoint G.projection
      G.quotient G.projection_eq G.localDiffeo HG A
    (NativeRotationSector.rhoSector G A).map val ≤
      intertwinerSpan ((rho B).comp reduceDeck)
        (inversePullback vol (curveDeckAction B) (deck_measurePreserving B) ℝ) := by
  let G := geometry B
  obtain ⟨lift, q, hlift, hq, hq4⟩ := NativeDeckLift.exists_native_lifts B
  exact NativeSectorEquivariance.rhoSector_le_isotypic G A reduceDeck (curveDeckAction B)
    lift q (rho B) hlift hq (NativeOctahedralRowsGeneration.himages B lift q hlift hq)
    (NativeDeckLiftKernel.reduceDeck_ker_of_quarter_fourth q hq4)
    (fun g => hgen B g (lift g) (hlift g)) (hqrow B q hq) (deck_measurePreserving B)

end Bolza.SpectralTrace.NativeOctahedralRows
