/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeFullEnergy
public import Bolza.LocalMaximalityCurveDensityRegularity
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency true
namespace Bolza.T3NativeDeformedMetric
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve ThinPartFermi
local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,Plane)

/-- A named boundary for the SAME constructed metric of the actual native field.
The definition contains no metric or transport correctness hypothesis. -/
@[irreducible] def metric (G : WPNativeBolzaEvaluation.Geometry)
    (x y : Fin 3 → ℝ) (phi : Space → ℝ)
    (hsmall : ∀ p,‖T3NativeFullEnergy.nativeMu G x y p‖<1) :
    RiemannianBundle (fun p : Space => TangentSpace C p) :=
  LocalMaximalityCurveMetric.bundle (g0:=G.metric)
    (T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y))
    (T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G x y))
    MeasurableFrame.canonicalCover phi hsmall

/-- Opacity is only an elaboration boundary; the actual metric is retained. -/
theorem metric_eq (G : WPNativeBolzaEvaluation.Geometry)
    (x y : Fin 3 → ℝ) (phi : Space → ℝ)
    (hsmall : ∀ p,‖T3NativeFullEnergy.nativeMu G x y p‖<1) :
    metric G x y phi hsmall=
      LocalMaximalityCurveMetric.bundle (g0:=G.metric)
        (T3QuadraticDictionary.mu G (T3NativeWPUnits.normalizedDirection G x y))
        (T3QuadraticDictionary.mu_compatible G (T3NativeWPUnits.normalizedDirection G x y))
        MeasurableFrame.canonicalCover phi hsmall := by
  unfold metric
  rfl

set_option diagnostics true in
/-- Derive the real-model cover isometry from the supplied actual complex-model
pullback for this metric, using the existing identity-model derivative proof. -/
theorem cover_isometry (G : WPNativeBolzaEvaluation.Geometry)
    (x y : Fin 3 → ℝ) (phi : Space → ℝ)
    (hsmall : ∀ p,‖T3NativeFullEnergy.nativeMu G x y p‖<1)
    (pr : ℍ → Space)
    (sm : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace C z),
      (metric G x y phi hsmall).g.inner (pr z)
        (mfderiv C C pr z v) (mfderiv C C pr z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w)) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI := LocalMaximalityModelMetric.bundle (gC:=metric G x y phi hsmall)
    ∀ (z : ℍ) (v w : TangentSpace C z),
      inner ℝ (mfderiv C P pr z v) (mfderiv C P pr z w)=
        upperMetric z (ThinPartFermiCovering.realTangent z v)
          (ThinPartFermiCovering.realTangent z w) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI := LocalMaximalityModelMetric.bundle (gC:=metric G x y phi hsmall)
  intro z v w
  exact LocalMaximalityCurveDensityRegularity.cover_isometry
    (metric G x y phi hsmall) pr sm hg z v w

end Bolza.T3NativeDeformedMetric
run_cmd do
  for n in [``Bolza.T3NativeDeformedMetric.metric,
      ``Bolza.T3NativeDeformedMetric.metric_eq,
      ``Bolza.T3NativeDeformedMetric.cover_isometry] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"
set_option pp.proofs true in
#print Bolza.T3NativeDeformedMetric.metric
#print axioms Bolza.T3NativeDeformedMetric.metric
set_option pp.proofs true in
#print Bolza.T3NativeDeformedMetric.metric_eq
#print axioms Bolza.T3NativeDeformedMetric.metric_eq
set_option pp.proofs true in
#print Bolza.T3NativeDeformedMetric.cover_isometry
#print axioms Bolza.T3NativeDeformedMetric.cover_isometry
