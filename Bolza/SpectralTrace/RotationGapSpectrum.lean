/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.NativeCountedSpectrumSource
import Bolza.SpectralTrace.EigenRegularityNative
import Bolza.ThinPartSourceThin

/-! Native counted basis on the original metric, with the zero mode removed
by the original volume integral. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.SpectralTrace.RotationGapSpectrum

open Bundle GluedCurve MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold UpperHalfPlane
open EigenRegularityNative (eigenspaceAt nativeVolume)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local instance rotationGapSpectrumCompact : CompactSpace Space := CurveAtlas.topology_model.1

local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)
variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "J" => ThinPartSourceH1.value G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "D" => ThinPartSourceOperator.dirichlet G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "U" => ThinPartSourceVolume.scalarL2Equiv G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG

private theorem inner_zero_of_const_pull (f x : Lp ℝ 2 (nativeVolume G))
    (hf : ∫ p, f p ∂nativeVolume G = 0) :
    letI := gR
    letI : CompactSpace (ThinPartEmbeddedCollar.Ambient G.group) := G.quotient.symm.compactSpace
    letI := ThinPartUniformizingAction.finite_volume G.group G.disjoint
      (ThinPartIsometryAnalytic.groups_analytic G.group)
    U x ∈ Submodule.span ℝ {ThinPartAmbientCentering.constantValue (h := G.disjoint) 1} →
    inner ℝ x f = 0 := by
  letI := gR
  letI : CompactSpace (ThinPartEmbeddedCollar.Ambient G.group) := G.quotient.symm.compactSpace
  letI := ThinPartUniformizingAction.finite_volume G.group G.disjoint
    (ThinPartIsometryAnalytic.groups_analytic G.group)
  intro hx
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hx
  rw [← (U).inner_map_map x f, ← hc, real_inner_smul_left]
  have hconst :
      inner ℝ (ThinPartAmbientCentering.constantValue (h := G.disjoint) 1) (U f) =
        ∫ p, f p ∂nativeVolume G := by
    change _ = ∫ p, f p ∂ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
    rw [← ThinPartSourceThin.integral_pull G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG f, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ThinPartAmbientCentering.constantValue_ae (h := G.disjoint) 1] with p hp
    rw [hp]
    simp
  rw [hconst, hf, mul_zero]

/-- The counted orthonormal basis has full H¹ weak eigenvectors. Mean zero kills
the coefficient at the constant basis vector. -/
theorem exists_basis :
    letI := gR
    ∃ (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (nativeVolume G))) (lambda : ℕ → ℝ) (w : ℕ → H),
      lambda 0 = 0 ∧ (∀ n, 0 < lambda (n + 1)) ∧
      (∀ n, J (w n) = b n) ∧
      (∀ n v, D (w n) v = inner ℝ (lambda n • b n) (J v)) ∧
      (∀ n, b n ∈ eigenspaceAt G A (lambda n)) ∧
      (∀ f : Lp ℝ 2 (nativeVolume G), (∫ p, f p ∂nativeVolume G) = 0 →
        inner ℝ (b 0) f = 0) := by
  letI := gR
  obtain ⟨b, lambda, w, _, _, hzero, hconst, hpos, _, hval, hweak, _⟩ :=
    NativeCountedSpectrumSource.exists_source_counted_weak_spectrum G.group G.disjoint
      G.projection G.quotient G.projection_eq G.localDiffeo HG A
  refine ⟨b, lambda, w, hzero, hpos, hval, hweak, ?_, ?_⟩
  · intro n
    apply (ThinPartSourceOperator.eigenspace_iff G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (lambda n) (b n)).mpr
    exact (ThinPartSourceOperator.operator_graph_iff G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG A (b n) (lambda n • b n)).mpr
      ⟨w n, hval n, hweak n⟩
  · intro f hf
    exact inner_zero_of_const_pull G f (b 0) hf hconst

end Bolza.SpectralTrace.RotationGapSpectrum
