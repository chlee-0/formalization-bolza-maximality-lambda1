/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3AxialBaseline
public import Bolza.WPNativeComplexCover
public import Bolza.ThinPartHolomorphicSource

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.T3NativeWPCover
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas WPNativeBolzaEvaluation
local notation "Ic" => 𝓘(ℝ,ℂ)
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- The already supplied SAME-G real cover is genuinely complex analytic. -/
theorem complex_localDiffeo (G : Geometry) : IsLocalDiffeomorph CC CC ω G.projection :=
  WPNativeComplexCover.actual_complex_localDiffeomorph G.projection G.localDiffeo
    MeasurableFrame.canonicalCover G.rho G.compatible G.positive G.metric G.assembled
    G.pullback G.signBase G.signPositive

theorem surjective (G : Geometry) : Function.Surjective G.projection :=
  WPNativeComplexCover.actual_surjective G.group G.projection G.quotient G.projection_eq

theorem covering (G : Geometry) : IsCoveringMap G.projection :=
  WPNativeComplexCover.actual_covering G.group G.projection G.quotient
    G.projection_eq G.disjoint

/-- No metric-isometry input is supplied for the actual holomorphic automorphism.
Its native hyperbolic lift and Schwarz rigidity derive the metric identity. -/
theorem metric (G : Geometry) (F : Diffeomorph CC CC Space Space ω)
    (p : Space) (v w : TangentSpace P p) :
    letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
    inner ℝ (mfderiv P P F p v) (mfderiv P P F p w)=inner ℝ v w := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  exact ThinPartHolomorphicSource.metric G.projection (covering G) (surjective G)
    (complex_localDiffeo G) G.localDiffeo F
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
      G.localDiffeo G.pullback) p v w

/-- The independently defined actual native atlas volume is preserved.
This proves no numerical chamber or degree-two change-of-variables formula. -/
theorem native_measurePreserving (G : Geometry) (F : Diffeomorph CC CC Space Space ω) :
    MeasurePreserving F (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  change MeasurePreserving F (ThinPartSourceAtlasVolume.atlasVolume (M:=Space))
    (ThinPartSourceAtlasVolume.atlasVolume (M:=Space))
  exact ThinPartHolomorphicSource.measurePreserving G.projection (covering G) (surjective G)
    (complex_localDiffeo G) G.localDiffeo F
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
      G.localDiffeo G.pullback)

end Bolza.T3NativeWPCover

run_cmd do
  for n in [
    ``Bolza.T3NativeWPCover.complex_localDiffeo,
    ``Bolza.T3NativeWPCover.surjective,
    ``Bolza.T3NativeWPCover.covering,
    ``Bolza.T3NativeWPCover.metric,
    ``Bolza.T3NativeWPCover.native_measurePreserving] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

set_option pp.proofs true in
#print Bolza.T3NativeWPCover.complex_localDiffeo
#print axioms Bolza.T3NativeWPCover.complex_localDiffeo
set_option pp.proofs true in
#print Bolza.T3NativeWPCover.surjective
#print axioms Bolza.T3NativeWPCover.surjective
set_option pp.proofs true in
#print Bolza.T3NativeWPCover.covering
#print axioms Bolza.T3NativeWPCover.covering
set_option pp.proofs true in
#print Bolza.T3NativeWPCover.metric
#print axioms Bolza.T3NativeWPCover.metric
set_option pp.proofs true in
#print Bolza.T3NativeWPCover.native_measurePreserving
#print axioms Bolza.T3NativeWPCover.native_measurePreserving
