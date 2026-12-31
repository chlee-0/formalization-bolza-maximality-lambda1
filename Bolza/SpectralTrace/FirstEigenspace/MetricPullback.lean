/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenRegularityNative
import Bolza.ThinPartSourceEquivariance

/-! Naturality of the native operator eigenspace under metric diffeomorphisms. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.FirstEigenspace.MetricPullback

open Bundle GluedCurve MeasureTheory Topology
open scoped ContDiff ENNReal Manifold UpperHalfPlane
open EigenRegularityNative (eigenspaceAt nativeVolume)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold
attribute [local irreducible] LocalMaximalityCurveMetric.bundle

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

set_option backward.isDefEq.respectTransparency false in
/-- A native metric diffeomorphism transports the complete weak operator equation. -/
theorem comp_mem_eigenspace (G : WPNativeBolzaEvaluation.Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (F : Diffeomorph P P Space Space ω)
    (hF : letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
      ∀ (p : Space) (u v : TangentSpace P p),
        inner ℝ (mfderiv P P F p u) (mfderiv P P F p v) = inner ℝ u v)
    (e : ℝ) (x : Lp ℝ 2 (nativeVolume G))
    (hmp : MeasurePreserving F (nativeVolume G) (nativeVolume G))
    (hx : x ∈ eigenspaceAt G A e) :
    Lp.compMeasurePreserving F hmp x ∈ eigenspaceAt G A e := by
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  let hg := LocalMaximalityCurveDensityRegularity.cover_isometry
    G.metric G.projection G.localDiffeo G.pullback
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection G.localDiffeo hg
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
      G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have he := ThinPartSourceEquivariance.eigenspace_iff G.group G.disjoint G.projection
    G.quotient G.projection_eq G.localDiffeo hg F hF A e x
  exact he.mpr hx

end Bolza.SpectralTrace.FirstEigenspace.MetricPullback
