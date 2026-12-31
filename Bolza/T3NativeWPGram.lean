/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3NativeWPDensity
public import Bolza.T3NativeWPMeasure
public import Bolza.SourceHermitian
public import Bolza.LocalMaximalityCurveCoefficient

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.T3NativeWPGram
open Complex Set Topology Bundle MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane ENNReal
open GluedCurve CurveAtlas WPNativeBolzaEvaluation
local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

/-- The inverse model derivative is the actual inverse of the installed
model-change tangent equivalence. No inverse compatibility law is an input. -/
theorem inverse_model (p : Space) (v : TangentSpace C p) :
    LocalMaximalityModelMetric.tangentEquiv p
      (mfderiv C P (fun q : Space => q) p v)=v := by
  change (LocalMaximalityModelMetric.tangentEquiv p).toContinuousLinearMap
    (mfderiv C P (fun q : Space => q) p v)=v
  rw [LocalMaximalityModelMetric.tangentEquiv_coe]
  have h := congrArg (fun L => L v) (mfderiv_comp (I:=C) (I':=P) (I'':=C) p
    (ThinPartRealModel.identity_to_complex.mdifferentiableAt (by simp))
    (ThinPartRealModel.identity_to_real.mdifferentiableAt (by simp)))
  have hid : mfderiv C C (fun q : Space => q) p=
      ContinuousLinearMap.id ℝ (TangentSpace C p) := mfderiv_id (I:=C) (x:=p)
  change mfderiv C C (fun q : Space => q) p v=
    mfderiv P C (fun q : Space => q) p (mfderiv C P (fun q : Space => q) p v) at h
  exact h.symm.trans (congrArg (fun L => L v) hid)

/-- The actual surjective isometric cover supplies metric regularity. Evaluation
on a continuous coordinate-unit section derives continuity of SAME G.rho. -/
theorem rho_continuous (G : Geometry) (i : Bool) (k : Kind) :
    Continuous (G.rho i k) := by
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
    G.localDiffeo (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback) (T3NativeWPCover.surjective G)
  obtain ⟨B,hB,hBe⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB:=P)
    (n:=ω) (F:=ThinPartFermi.Plane) (E:=fun p : Space => TangentSpace P p)
  letI : IsContinuousRiemannianBundle ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := ⟨B,hB.continuous,hBe⟩
  let s : FrameRegularity.Patch i k → TangentBundle C Space :=
    FrameRegularity.frameSection i k (fun _ => (1:ℝ)) 0
  have hs : Continuous s := FrameRegularity.frameSection_continuous i k
    (fun _ => (1:ℝ)) continuous_const (fun _ => zero_lt_one) 0
  let t : FrameRegularity.Patch i k → TangentBundle P Space :=
    fun p => tangentMap C P (fun q : Space => q) (s p)
  have ht : Continuous t :=
    (ThinPartRealModel.identity_to_real.continuous_tangentMap (by simp)).comp hs
  have hinner := ht.inner_bundle ht
  apply hinner.congr
  intro p
  change inner ℝ
    (mfderiv C P (fun q : Space => q) p.val
      (LocalConformalFrame.frame i k p.val p.property 1 0))
    (mfderiv C P (fun q : Space => q) p.val
      (LocalConformalFrame.frame i k p.val p.property 1 0))=G.rho i k p
  simp only [LocalMaximalityModelMetric.inner_eq (gC:=G.metric),inverse_model]
  exact (LocalMaximalityCurveCoefficient.rho_unit (g0:=G.metric)
    MeasurableFrame.canonicalCover G.rho G.compatible G.assembled i k p).symm

/-- The six-real-column source Gram is a scalar for the independently defined
SAME-G native atlas volume. All density and measure premises are proved. -/
theorem six_gram_scalar (G : Geometry) :
    letI := T3NativeWPMeasure.finite_native_volume G
    QuadraticGram.gram MeasurableFrame.canonicalCover G.rho G.compatible
      (rho_continuous G) G.positive
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)=
    SourceHermitian.weight MeasurableFrame.canonicalCover G.rho
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) •
        (1 : Matrix (Fin 3 × Fin 2) (Fin 3 × Fin 2) ℝ) := by
  letI := T3NativeWPMeasure.finite_native_volume G
  exact SourceHermitian.six_gram_scalar MeasurableFrame.canonicalCover G.rho
    G.compatible (rho_continuous G) G.positive
    (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)
    (T3NativeWPDensity.density_invariant G) (T3NativeWPGenerators.native_measurePreserving G)

/-- The common weight is a strictly positive exact native integral. It is not
identified with a numerical sphere/chamber integral or assigned a decimal. -/
theorem weight_positive (G : Geometry) :
    letI := T3NativeWPMeasure.finite_native_volume G
    letI := T3NativeWPMeasure.positive_native_volume G
    0<SourceHermitian.weight MeasurableFrame.canonicalCover G.rho
      (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric) := by
  letI := T3NativeWPMeasure.finite_native_volume G
  letI := T3NativeWPMeasure.positive_native_volume G
  exact SourceHermitian.weight_positive MeasurableFrame.canonicalCover G.rho
    G.compatible (rho_continuous G) G.positive
    (LocalMaximalityCurveModelVolume.realAtlasVolume G.metric)

end Bolza.T3NativeWPGram

run_cmd do
  for n in [
    ``Bolza.T3NativeWPGram.inverse_model,
    ``Bolza.T3NativeWPGram.rho_continuous,
    ``Bolza.T3NativeWPGram.six_gram_scalar,
    ``Bolza.T3NativeWPGram.weight_positive] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

set_option pp.proofs true in
#print Bolza.T3NativeWPGram.inverse_model
#print axioms Bolza.T3NativeWPGram.inverse_model
set_option pp.proofs true in
#print Bolza.T3NativeWPGram.rho_continuous
#print axioms Bolza.T3NativeWPGram.rho_continuous
set_option pp.proofs true in
#print Bolza.T3NativeWPGram.six_gram_scalar
#print axioms Bolza.T3NativeWPGram.six_gram_scalar
set_option pp.proofs true in
#print Bolza.T3NativeWPGram.weight_positive
#print axioms Bolza.T3NativeWPGram.weight_positive
