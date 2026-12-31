/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.T3JointNativeForms
public import Bolza.LocalMaximalityCurveH1Coefficient
public import Mathlib.Analysis.Normed.Module.FiniteDimension

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
namespace Bolza.T3NativeH1Coefficient
open Complex Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve WPNativeBolzaEvaluation
local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "B" => ℂ →L[ℝ] ℂ →L[ℝ] ℝ
attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

section Coordinates
variable [gC : RiemannianBundle (fun p : Space => TangentSpace C p)]

/-- The installed metric, with no prior base-point continuity assertion. -/
def metricForm (p : Space) : TangentSpace C p →L[ℝ] TangentSpace C p →L[ℝ] ℝ :=
  innerSL ℝ

theorem dual_coordinates (p0 p : Space) (hp : p∈(chartAt ℂ p0).source)
    (L : TangentSpace C p →L[ℝ] ℝ) (v : ℂ) :
    ((trivializationAt (ℂ →L[ℝ] ℝ) (fun p : Space => TangentSpace C p →L[ℝ] ℝ) p0).continuousLinearMapAt ℝ p L) v=
      L ((trivializationAt ℂ (TangentSpace C : Space → Type _) p0).symmL ℝ p v) := by
  have hb : p∈(trivializationAt (ℂ →L[ℝ] ℝ)
      (fun p : Space => TangentSpace C p →L[ℝ] ℝ) p0).baseSet := ⟨hp,Set.mem_univ p⟩
  rw [Trivialization.continuousLinearMapAt_apply_of_mem (R:=ℝ) _ hb]
  simp [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates]

theorem form_coordinates (p0 p : Space) (hp : p∈(chartAt ℂ p0).source) (u v : ℂ) :
    (trivializationAt B
      (fun p : Space => TangentSpace C p →L[ℝ] TangentSpace C p →L[ℝ] ℝ) p0
        ⟨p,metricForm p⟩).2 u v=
      inner ℝ ((trivializationAt ℂ (TangentSpace C : Space → Type _) p0).symmL ℝ p u)
        ((trivializationAt ℂ (TangentSpace C : Space → Type _) p0).symmL ℝ p v) := by
  simp only [hom_trivializationAt_apply,ContinuousLinearMap.inCoordinates,
    ContinuousLinearMap.comp_apply]
  rw [dual_coordinates p0 p hp]
  rfl

/-- Fixed model vectors give continuous local sections of the ORIGINAL C bundle. -/
theorem inverse_section_continuousAt (p0 : Space) (u : ℂ) :
    ContinuousAt (fun p : Space =>
      (⟨p,(trivializationAt ℂ (TangentSpace C : Space → Type _) p0).symmL ℝ p u⟩ :
        TangentBundle C Space)) p0 := by
  let e := trivializationAt ℂ (TangentSpace C : Space → Type _) p0
  have ht : ContinuousOn (fun p : Space => (⟨p,e.symm p u⟩ : TangentBundle C Space)) e.baseSet :=
    e.continuousOn_symm.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun p hp => ⟨hp,Set.mem_univ u⟩)
  have hp0 : p0∈e.baseSet := mem_baseSet_trivializationAt ℂ (TangentSpace C) p0
  apply (ht.continuousAt (e.open_baseSet.mem_nhds hp0)).congr_of_eventuallyEq
  filter_upwards [e.open_baseSet.mem_nhds hp0] with p hp
  change (⟨p,e.symmL ℝ p u⟩ : TangentBundle C Space)=⟨p,e.symm p u⟩
  exact congrArg (fun v : TangentSpace C p => (⟨p,v⟩ : TangentBundle C Space))
    (e.symmL_apply hp u)

end Coordinates

/-- Continuity of THIS supplied C metric follows from the actual P metric and
identity tangent map. No independent continuous metric is introduced. -/
theorem metric_continuous (G : Geometry) :
    letI := G.metric
    IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace C p) := by
  letI := G.metric
  letI := LocalMaximalityModelMetric.bundle (gC:=G.metric)
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle G.projection
    G.localDiffeo (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback) (T3NativeWPCover.surjective G)
  obtain ⟨Q,hQ,hQe⟩ := IsContMDiffRiemannianBundle.exists_contMDiff (IB:=P)
    (n:=ω) (F:=ThinPartFermi.Plane) (E:=fun p : Space => TangentSpace P p)
  letI : IsContinuousRiemannianBundle ThinPartFermi.Plane
      (fun p : Space => TangentSpace P p) := ⟨Q,hQ.continuous,hQe⟩
  refine ⟨metricForm,?_,fun p u v => rfl⟩
  rw [continuous_iff_continuousAt]
  intro p0
  rw [FiberBundle.continuousAt_section]
  apply continuousAt_clm_apply.mpr
  intro u
  apply continuousAt_clm_apply.mpr
  intro v
  have hid : Continuous (tangentMap C P (fun q : Space => q)) :=
    ThinPartRealModel.identity_to_real.continuous_tangentMap (by simp)
  have hu := hid.continuousAt.comp (inverse_section_continuousAt p0 u)
  have hv := hid.continuousAt.comp (inverse_section_continuousAt p0 v)
  have hi := hu.inner_bundle hv
  apply hi.congr_of_eventuallyEq
  filter_upwards [(chartAt ℂ p0).open_source.mem_nhds (mem_chart_source ℂ p0)] with p hp
  rw [form_coordinates p0 p hp]
  change G.metric.g.inner p
    ((trivializationAt ℂ (TangentSpace C : Space → Type _) p0).symmL ℝ p u)
    ((trivializationAt ℂ (TangentSpace C : Space → Type _) p0).symmL ℝ p v)=
    G.metric.g.inner p
      (LocalMaximalityModelMetric.tangentEquiv p
        (mfderiv C P (fun q : Space => q) p
          ((trivializationAt ℂ (TangentSpace C : Space → Type _) p0).symmL ℝ p u)))
      (LocalMaximalityModelMetric.tangentEquiv p
        (mfderiv C P (fun q : Space => q) p
          ((trivializationAt ℂ (TangentSpace C : Space → Type _) p0).symmL ℝ p v)))
  simp only [T3NativeWPGram.inverse_model]

variable (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
local notation "gR" => LocalMaximalityModelMetric.bundle (gC:=G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback
local notation "H0" => ThinPartSourceH1.ScalarH1 G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "mu0" => ThinPartSourceVolume.metricVolume G.group G.disjoint G.quotient
local notation "GRAD" => ThinPartSourceH1.gradient G.group G.disjoint G.projection G.quotient
  G.projection_eq G.localDiffeo HG A
local notation "RAW" => LocalMaximalityCurveH1Coefficient.raw MeasurableFrame.canonicalCover G.rho

/-- Reuse the proved quotient admission on the actual full G/A H1 graph. The
algebraic section is proved linear; chosen L2 representatives are not assumed linear. -/
theorem quotient_admission : letI := gR;
    ∃ d : H0 →ₗ[ℝ] Lp ℂ 2 mu0,
      (∀ u,MemLp (RAW (GRAD u)) 2 mu0) ∧
      (∀ u,d u =ᵐ[mu0] RAW (GRAD u)) ∧
      ∃ D : H0 →ₗ[ℝ] (Space → ℂ),
        (∀ u,MemLp (D u) 2 mu0) ∧ (∀ u,D u =ᵐ[mu0] RAW (GRAD u)) := by
  letI := G.metric
  letI := metric_continuous G
  letI := gR
  exact LocalMaximalityCurveH1Coefficient.quotient_admission
    MeasurableFrame.canonicalCover G.rho G.compatible G.assembled
    G.projection G.localDiffeo G.pullback G.group G.disjoint G.quotient G.projection_eq A

theorem smooth_raw_ae (f : Space → ℝ) (hf : ContMDiff C 𝓘(ℝ,ℝ) ∞ f) :
    letI := gR
    RAW (GRAD (T3AxialBaseline.liftSmooth G A f hf)) =ᵐ[mu0]
      RAW (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f) := by
  letI := gR
  exact LocalMaximalityCurveH1Coefficient.raw_congr_ae _ _ _ _ _
    (T3AxialBaseline.liftSmooth_gradient G A f hf)

theorem corrector_raw_ae (x : Fin 3 → ℝ) (i : Fin 3) :
    letI := gR
    RAW (GRAD (T3JointNativeForms.nativeCorrector G A x i)) =ᵐ[mu0]
      RAW (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
        (T3JointNativeForms.nativeCorrectorValue G x i)) := by
  letI := gR
  exact LocalMaximalityCurveH1Coefficient.raw_congr_ae _ _ _ _ _
    (T3JointNativeForms.nativeCorrector_gradient G A x i)

/-- ONE derived coefficient map covers every actual smooth trial and all corrected
real directions at the same Geometry, cover, weight and native measure. -/
theorem one_coefficient_map : letI := gR;
    ∃ D : H0 →ₗ[ℝ] (Space → ℂ),
      (∀ u,MemLp (D u) 2 mu0) ∧
      (∀ u,D u =ᵐ[mu0] RAW (GRAD u)) ∧
      (∀ (f : Space → ℝ) (hf : ContMDiff C 𝓘(ℝ,ℝ) ∞ f),
        D (T3AxialBaseline.liftSmooth G A f hf) =ᵐ[mu0]
          RAW (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient f)) ∧
      (∀ (x : Fin 3 → ℝ) (i : Fin 3),
        D (T3JointNativeForms.nativeCorrector G A x i) =ᵐ[mu0]
          RAW (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
            (T3JointNativeForms.nativeCorrectorValue G x i))) := by
  letI := gR
  obtain ⟨d,hm,hd,D,hD,hDa⟩ := quotient_admission G A
  exact ⟨D,hD,hDa,fun f hf => (hDa _).trans (smooth_raw_ae G A f hf),
    fun x i => (hDa _).trans (corrector_raw_ae G A x i)⟩

end Bolza.T3NativeH1Coefficient

run_cmd do
  for n in [
    ``Bolza.T3NativeH1Coefficient.metricForm,
    ``Bolza.T3NativeH1Coefficient.dual_coordinates,
    ``Bolza.T3NativeH1Coefficient.form_coordinates,
    ``Bolza.T3NativeH1Coefficient.inverse_section_continuousAt,
    ``Bolza.T3NativeH1Coefficient.metric_continuous,
    ``Bolza.T3NativeH1Coefficient.quotient_admission,
    ``Bolza.T3NativeH1Coefficient.smooth_raw_ae,
    ``Bolza.T3NativeH1Coefficient.corrector_raw_ae,
    ``Bolza.T3NativeH1Coefficient.one_coefficient_map] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

set_option pp.proofs true in
#print Bolza.T3NativeH1Coefficient.metricForm
#print axioms Bolza.T3NativeH1Coefficient.metricForm

set_option pp.proofs true in
#print Bolza.T3NativeH1Coefficient.dual_coordinates
#print axioms Bolza.T3NativeH1Coefficient.dual_coordinates

set_option pp.proofs true in
#print Bolza.T3NativeH1Coefficient.form_coordinates
#print axioms Bolza.T3NativeH1Coefficient.form_coordinates

set_option pp.proofs true in
#print Bolza.T3NativeH1Coefficient.inverse_section_continuousAt
#print axioms Bolza.T3NativeH1Coefficient.inverse_section_continuousAt

set_option pp.proofs true in
#print Bolza.T3NativeH1Coefficient.metric_continuous
#print axioms Bolza.T3NativeH1Coefficient.metric_continuous

set_option pp.proofs true in
#print Bolza.T3NativeH1Coefficient.quotient_admission
#print axioms Bolza.T3NativeH1Coefficient.quotient_admission

set_option pp.proofs true in
#print Bolza.T3NativeH1Coefficient.smooth_raw_ae
#print axioms Bolza.T3NativeH1Coefficient.smooth_raw_ae

set_option pp.proofs true in
#print Bolza.T3NativeH1Coefficient.corrector_raw_ae
#print axioms Bolza.T3NativeH1Coefficient.corrector_raw_ae

set_option pp.proofs true in
#print Bolza.T3NativeH1Coefficient.one_coefficient_map
#print axioms Bolza.T3NativeH1Coefficient.one_coefficient_map
