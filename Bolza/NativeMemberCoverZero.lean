/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeMemberCover

@[expose] public section
noncomputable section

namespace Bolza.NativeMemberCoverZero

open Bundle GluedCurve CurveAtlas
open scoped ContDiff Manifold UpperHalfPlane

local notation "ComplexModel" => 𝓘(ℝ, ℂ)
local notation "zeroMu" => fun (G : WPNativeBolzaEvaluation.Geometry) =>
  T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G 0 0)
local notation "zeroCompat" => fun (G : WPNativeBolzaEvaluation.Geometry) =>
  T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G 0 0)
local notation "frameCover" => MeasurableFrame.canonicalCover

set_option autoImplicit false in
theorem bound_zero_lt : T3NativeAnalyticInputsBoundEq.bound 0 0 < 1 := by
  simp [T3NativeAnalyticInputsBoundEq.bound]

set_option autoImplicit false in
set_option maxHeartbeats 1000000 in
/-- With zero native coordinates and zero conformal factor, the deformed pairing is the base pairing. -/
theorem baseline_pairing (G : WPNativeBolzaEvaluation.Geometry)
    (hSB : WPNativeBolzaEvaluation.S_B) (p : Space) (v u : TangentSpace ComplexModel p) :
    (LocalMaximalityCurveMetric.bundle (g0 := G.metric) (zeroMu G) (zeroCompat G)
      frameCover (fun _ => 0)
      (T3NativeAnalyticEnergyProofAlias.inputs hSB G 0 0 bound_zero_lt).2.2.1).g.inner p v u =
    G.metric.g.inner p v u := by
  have hcoeff (i : Bool) (k : Kind) (q : FrameRegularity.Patch i k) : zeroMu G i k q = 0 := by
    simp [T3QuadraticDictionary.mu_expansion, T3NativeWPUnits.normalizedDirection,
      T3QuadraticDictionary.direction]
  obtain ⟨i, k, hp⟩ := CurveAtlas.cover p
  have hzero (a : TangentSpace ComplexModel p) : BeltramiTensor.tensor (zeroMu G) frameCover p a = 0 := by
    rw [BeltramiTensor.tensor_in_chart (zeroMu G) (zeroCompat G) frameCover i k p hp, hcoeff]
    change (LocalConformalFrame.coordinates i k p hp).symm (0 * _) = 0
    simp
  let hs := (T3NativeAnalyticEnergyProofAlias.inputs hSB G 0 0 bound_zero_lt).2.2.1
  change LocalMaximalityDeformedMetric.form (g0 := G.metric)
    (LocalMaximalityCurveMetric.distortion (zeroMu G) (zeroCompat G) frameCover hs)
    (LocalMaximalityCurveMetric.weight (fun _ => 0)) p v u = _
  rw [LocalMaximalityDeformedMetric.form_apply (g0 := G.metric)]
  change LocalMaximalityCurveMetric.weight (fun _ => 0) p *
    G.metric.g.inner p (v + BeltramiTensor.tensor (zeroMu G) frameCover p v)
      (u + BeltramiTensor.tensor (zeroMu G) frameCover p u) = _
  simp only [hzero, add_zero, LocalMaximalityCurveMetric.weight, mul_zero, Real.exp_zero, one_mul]

set_option autoImplicit false in
set_option maxHeartbeats 1000000 in
/-- The two bundles agree because their fiber pairings agree. -/
theorem baseline_metric (G : WPNativeBolzaEvaluation.Geometry)
    (hSB : WPNativeBolzaEvaluation.S_B) :
    LocalMaximalityCurveMetric.bundle (g0 := G.metric) (zeroMu G) (zeroCompat G)
      frameCover (fun _ => 0)
      (T3NativeAnalyticEnergyProofAlias.inputs hSB G 0 0 bound_zero_lt).2.2.1 = G.metric := by
  let m := LocalMaximalityCurveMetric.bundle (g0 := G.metric) (zeroMu G) (zeroCompat G)
    frameCover (fun _ => 0)
    (T3NativeAnalyticEnergyProofAlias.inputs hSB G 0 0 bound_zero_lt).2.2.1
  have hi : m.g.inner = G.metric.g.inner := by
    funext p
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    exact baseline_pairing G hSB p v
  have hg (a b : RiemannianMetric (fun p : Space => TangentSpace ComplexModel p))
      (h : a.inner = b.inner) : a = b := by
    cases a
    cases b
    cases h
    rfl
  change (⟨m.g⟩ : RiemannianBundle (fun p : Space => TangentSpace ComplexModel p)) = ⟨G.metric.g⟩
  rw [hg m.g G.metric.g hi]

set_option autoImplicit false in
set_option maxHeartbeats 1000000 in
/-- The base geometry supplies the covering used by `ofCovering` at zero. -/
def baseline (G : WPNativeBolzaEvaluation.Geometry) (hSB : WPNativeBolzaEvaluation.S_B) :
    NativeRegionTwoFamily.MemberCover G 0 0 hSB bound_zero_lt := by
  have cov := (ThinPartAmbientCharts.projection_covering G.group G.disjoint).homeomorph_comp G.quotient
  have he : G.quotient ∘ ThinPartEmbeddedCollar.ambientProjection G.group = G.projection :=
    funext G.projection_eq
  rw [he] at cov
  refine NativeMemberCover.ofCovering G 0 0 hSB bound_zero_lt (fun _ => 0) G.projection
    G.localDiffeo ?_ cov
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective G.group G.projection
      G.quotient G.projection_eq)
  intro z v u
  rw [baseline_metric G hSB]
  exact G.pullback z v u

end Bolza.NativeMemberCoverZero

#print axioms Bolza.NativeMemberCoverZero.bound_zero_lt
#print axioms Bolza.NativeMemberCoverZero.baseline_pairing
#print axioms Bolza.NativeMemberCoverZero.baseline_metric
#print axioms Bolza.NativeMemberCoverZero.baseline
