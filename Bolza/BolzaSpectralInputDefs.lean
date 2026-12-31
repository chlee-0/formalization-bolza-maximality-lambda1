/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeFullEnergy
public import Bolza.ThinPartFormMinMax
public import Bolza.ThinPartIntrinsicSpectrum

/-! Spectral definitions and the intrinsic/source identity on the fixed Bolza curve. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.BolzaSpectralInput
open Set Topology Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve
local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- Exact Temple lower bound; not a new definition of the eigenvalue. -/
def lower : ℝ := 3838882375554/1000000000000
/-- The manuscript's outward upper endpoint for the actual first value. -/
def upper : ℝ := 3838887282/1000000000
/-- Fourth positive mean-zero value: the constant mode is excluded. -/
def cutoff : ℝ := 531887/100000

variable (G : WPNativeBolzaEvaluation.Geometry)
  (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

/-- SAME supplied original metric volume, with no unit-mass rescaling. -/
def nativeVolume : Measure Space :=
  LocalMaximalityCurveDensityTransport.sourceVolume G.metric G.group G.disjoint G.quotient

/-- The actual sharp source value, already identified with intrinsic lambda1. -/
def lambdaB : ℝ := by
  letI := gR
  exact ThinPartSourceThin.firstValue G.group G.disjoint G.quotient A

/-- Entire eigenspace of the actual nonnegative weak Laplacian on native L2. -/
def eigenspace : Submodule ℝ (Lp ℝ 2 (nativeVolume G)) := by
  letI := gR
  exact ThinPartSourceOperator.eigenspace G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A (lambdaB G A)

/-- Fourth min-max value of mean-zero planes in the FULL original H1 domain.
Its dimension counts multiplicity. It is not the fourth distinct eigenvalue. -/
def fourthValue : ℝ := by
  letI := gR
  exact ThinPartFormMinMax.formFourthValue G.group G.disjoint G.projection G.quotient
    G.projection_eq G.localDiffeo HG A

/-- The existing intrinsic/source identity fixes the SAME original metric.
This connection introduces no extra spectral or geometric correctness input. -/
theorem intrinsic_eq :
    letI := gR
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
      G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective
        G.group G.projection G.quotient G.projection_eq)
    letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
        (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
    ThinPartIntrinsicSpectrum.lambda1 (M:=Space) = lambdaB G A := by
  letI := gR
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
    G.localDiffeo HG (LocalMaximalityCurveDensityTransport.sourceCover_surjective
      G.group G.projection G.quotient G.projection_eq)
  letI : IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n:=ω) (by simp)
  exact ThinPartIntrinsicSpectrum.lambda1_eq_firstValue G.group G.disjoint
    G.projection G.quotient G.projection_eq G.localDiffeo HG A
end Bolza.BolzaSpectralInput

run_cmd do
  for n in [``Bolza.BolzaSpectralInput.lower,
      ``Bolza.BolzaSpectralInput.upper,
      ``Bolza.BolzaSpectralInput.cutoff,
      ``Bolza.BolzaSpectralInput.nativeVolume,
      ``Bolza.BolzaSpectralInput.lambdaB,
      ``Bolza.BolzaSpectralInput.eigenspace,
      ``Bolza.BolzaSpectralInput.fourthValue,
      ``Bolza.BolzaSpectralInput.intrinsic_eq] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"
set_option pp.proofs true in
#print Bolza.BolzaSpectralInput.lower
#print axioms Bolza.BolzaSpectralInput.lower
set_option pp.proofs true in
#print Bolza.BolzaSpectralInput.upper
#print axioms Bolza.BolzaSpectralInput.upper
set_option pp.proofs true in
#print Bolza.BolzaSpectralInput.cutoff
#print axioms Bolza.BolzaSpectralInput.cutoff
set_option pp.proofs true in
#print Bolza.BolzaSpectralInput.nativeVolume
#print axioms Bolza.BolzaSpectralInput.nativeVolume
set_option pp.proofs true in
#print Bolza.BolzaSpectralInput.lambdaB
#print axioms Bolza.BolzaSpectralInput.lambdaB
set_option pp.proofs true in
#print Bolza.BolzaSpectralInput.eigenspace
#print axioms Bolza.BolzaSpectralInput.eigenspace
set_option pp.proofs true in
#print Bolza.BolzaSpectralInput.fourthValue
#print axioms Bolza.BolzaSpectralInput.fourthValue
set_option pp.proofs true in
#print Bolza.BolzaSpectralInput.intrinsic_eq
#print axioms Bolza.BolzaSpectralInput.intrinsic_eq
