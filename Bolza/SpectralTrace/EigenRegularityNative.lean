/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartSourceOperator
import Bolza.T3AxialBaseline
import Bolza.SpectralTrace.EigenRegularityDeck
import Bolza.SpectralTrace.EigenRegularityMass

noncomputable section

namespace Bolza.SpectralTrace.EigenRegularityNative

open Bundle GluedCurve InnerProductSpace MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane
open ThinPartAmbientCharts (action branch)
open WPNativeBolzaEvaluation (Geometry)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "value" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A

/-- The measure in the native spectral input, defined from the same metric and quotient. -/
abbrev nativeVolume : Measure Space :=
  LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint G.quotient

/-- The original source eigenspace at an arbitrary real eigenvalue. -/
abbrev eigenspaceAt (e : ℝ) : Submodule ℝ (Lp ℝ 2 (nativeVolume G)) := by
  letI := gR
  exact ThinPartSourceOperator.eigenspace G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A e

/-- The actual full form equation. The test ranges over the entire native H¹ space. -/
theorem eigenspace_weak {e : ℝ} {v : Lp ℝ 2 (nativeVolume G)}
    (hv : v ∈ eigenspaceAt G A e) :
    letI := gR
    ∃ u : H, value u = v ∧ ∀ w : H,
      ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
        G.projection_eq G.localDiffeo HG A u w = e * inner ℝ v (value w) := by
  letI := gR
  let x : Lp ℝ 2 (ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient) := v
  have hEigen := (ThinPartSourceOperator.eigenspace_iff G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG A e x).mp hv
  obtain ⟨u, hu, hw⟩ := (ThinPartSourceOperator.operator_graph_iff G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG A x (e • x)).mp hEigen
  exact ⟨u, hu, fun w => (hw w).trans (real_inner_smul_left _ _ _)⟩

/-- Local mass transport on the actual injective branches of the native projection. -/
theorem lift_memLp_on_branch (v : Lp ℝ 2 (nativeVolume G)) (z : ℍ) :
    MemLp (fun w : ℍ => v (G.projection w)) 2
      (volume.restrict (branch G.group G.disjoint z).target) := by
  letI := gR
  exact EigenRegularityMass.memLp_on_branch G.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group) G.quotient.toMeasurableEquiv
    (ThinPartSourceVolume.measurePreserving G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG)
    G.projection G.projection_eq (Lp.memLp v) z

/-- A continuous representative of a pulled-back source function is deck invariant everywhere. -/
theorem deck_invariant_of_ae_lift {u : Space → ℝ} {f : ℍ → ℝ}
    (hf : Continuous f) (hae : f =ᵐ[(volume : Measure ℍ)] (fun z => u (G.projection z))) :
    letI := action G.group
    ∀ (γ : G.group) (z : ℍ), f (γ • z) = f z :=
  EigenRegularityDeck.invariant_of_ae_lift G hf hae

end Bolza.SpectralTrace.EigenRegularityNative
