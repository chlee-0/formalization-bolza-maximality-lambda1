/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeWPCover
public import Bolza.LocalMaximalityModelSourceTrial

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.T3NativeWPMeasure
open Set Topology MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal
open GluedCurve WPNativeBolzaEvaluation
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- The independently defined actual native atlas volume equals the same
supplied quotient's metric volume. No numerical measure is identified. -/
theorem native_volume (G : Geometry) :
    letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
    LocalMaximalityCurveModelVolume.realAtlasVolume G.metric=
      ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  change ThinPartSourceAtlasVolume.atlasVolume (M:=Space)=
    ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
  exact LocalMaximalityModelSourceTrial.native_volume (gC:=G.metric)
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
      G.localDiffeo G.pullback)

/-- Compactness and the existing actual source-volume theorem give finiteness. -/
theorem finite_native_volume (G : Geometry) :
    IsFiniteMeasure (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  rw [native_volume G]
  exact LocalMaximalityModelSourceTrial.finite_volume (gC:=G.metric)
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
      G.localDiffeo G.pullback)

/-- The actual native volume has full support, without a source-measure premise. -/
theorem positive_native_volume (G : Geometry) :
    (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric).IsOpenPosMeasure := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  rw [native_volume G]
  constructor
  intro U hU hne
  exact ne_of_gt (ThinPartSourceVolume.metricVolume_open_positive
    G.group G.disjoint G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry G.metric G.projection
      G.localDiffeo G.pullback) U hU hne)

end Bolza.T3NativeWPMeasure

run_cmd do
  for n in [
    ``Bolza.T3NativeWPMeasure.native_volume,
    ``Bolza.T3NativeWPMeasure.finite_native_volume,
    ``Bolza.T3NativeWPMeasure.positive_native_volume] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

set_option pp.proofs true in
#print Bolza.T3NativeWPMeasure.native_volume
#print axioms Bolza.T3NativeWPMeasure.native_volume
set_option pp.proofs true in
#print Bolza.T3NativeWPMeasure.finite_native_volume
#print axioms Bolza.T3NativeWPMeasure.finite_native_volume
set_option pp.proofs true in
#print Bolza.T3NativeWPMeasure.positive_native_volume
#print axioms Bolza.T3NativeWPMeasure.positive_native_volume
