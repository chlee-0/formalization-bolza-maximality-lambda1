/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPHarmonicBoundedness
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bolza.WPNativeBeltramiField
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas LocalConformalFrame FrameChange
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

/-- Independent fiberwise continuous REAL tangent endomorphism field. -/
def Field := ∀ p : Space,TangentSpace Ir p →L[ℝ] TangentSpace Ir p

theorem tangent_finite (p : Space) : FiniteDimensional ℝ (TangentSpace Ir p) := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  exact FiniteDimensional.of_injective (coordinates i k p hp).toLinearEquiv.toLinearMap
    (coordinates i k p hp).injective

/-- Use the existing actual tangent tensor; finite-dimensional fibers supply continuity. -/
def forward (mu : WPHarmonicNorm.LocalFamily) (C : MeasurableFrame.Cover) : Field :=
  fun p => letI := tangent_finite p;(BeltramiTensor.tensor mu C p).toContinuousLinearMap

theorem forward_apply (mu : WPHarmonicNorm.LocalFamily) (C : MeasurableFrame.Cover)
    (p : Space) (v : TangentSpace Ir p) : forward mu C p v=BeltramiTensor.tensor mu C p v := rfl

/-- Actual chart differential on BOTH tangent inputs, not a chosen tensor image. -/
def chartMap (F : Field) (i : Bool) (k : Kind) (p : Space) (hp : p∈(chart i k).source) :
    ℂ →L[ℝ] ℂ :=
  (coordinates i k p hp).toContinuousLinearMap.comp
    ((F p).comp (coordinates i k p hp).symm.toContinuousLinearMap)

def coefficients (F : Field) : WPHarmonicNorm.LocalFamily :=
  fun i k p => chartMap F i k p.val p.property 1

/-- Independent anti-I condition on the real coordinate columns. -/
def AntiI (F : Field) : Prop := ∀ i k (p : FrameRegularity.Patch i k),
  chartMap F i k p.val p.property I= -I*chartMap F i k p.val p.property 1

/-- Harmonicity is genuine weighted coefficient holomorphy on parameter domains. -/
def Harmonic (F : Field) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) : Prop :=
  WPHarmonicTensorAdmission.Harmonic (coefficients F) rho

theorem reconstruction (F : Field) (hF : AntiI F) (i : Bool) (k : Kind)
    (p : Space) (hp : p∈(chart i k).source) (v : TangentSpace Ir p) :
    coordinates i k p hp (F p v)=coefficients F i k ⟨p,hp⟩*conj (coordinates i k p hp v) := by
  have h := WPDiskRealHarmonicPullback.linear_negative (chartMap F i k p hp)
    (hF i k ⟨p,hp⟩) (coordinates i k p hp v)
  simpa only [chartMap,coefficients,ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe,ContinuousLinearEquiv.symm_apply_apply] using h

theorem compatible (F : Field) (hF : AntiI F) : BeltramiEnergy.Compatible (coefficients F) := by
  intro i j k l p hp hq
  have hc : conj (multiplier i j k l p)≠0 := by
    simpa using multiplier_ne_zero i j k l p hp hq
  have hv : coordinates j l p hq ((coordinates i k p hp).symm 1)=multiplier i j k l p := by
    rw [coordinates_change i j k l p hp hq,ContinuousLinearEquiv.apply_symm_apply,mul_one]
  have ht := coordinates_change i j k l p hp hq (F p ((coordinates i k p hp).symm 1))
  rw [reconstruction F hF j l p hq,hv,reconstruction F hF i k p hp,
    ContinuousLinearEquiv.apply_symm_apply,map_one,mul_one] at ht
  apply mul_right_cancel₀ hc
  change _ = (coefficients F i k ⟨p,hp⟩*(conj ((‖multiplier i j k l p‖:ℂ)/multiplier i j k l p))^2)*conj (multiplier i j k l p)
  rw [mul_assoc,BeltramiTensor.phase_multiplier _ (multiplier_ne_zero i j k l p hp hq)]
  exact ht.trans (mul_comm _ _)

theorem forward_in_chart (mu : WPHarmonicNorm.LocalFamily) (hc : BeltramiEnergy.Compatible mu)
    (C : MeasurableFrame.Cover) (i : Bool) (k : Kind) (p : Space)
    (hp : p∈(chart i k).source) (z : ℂ) : chartMap (forward mu C) i k p hp z=mu i k ⟨p,hp⟩*conj z := by
  change coordinates i k p hp (BeltramiTensor.tensor mu C p ((coordinates i k p hp).symm z))=_
  rw [BeltramiTensor.tensor_in_chart mu hc C i k p hp,BeltramiTensor.coordinates_local,
    ContinuousLinearEquiv.apply_symm_apply]

theorem forward_antiI (mu : WPHarmonicNorm.LocalFamily) (hc : BeltramiEnergy.Compatible mu)
    (C : MeasurableFrame.Cover) : AntiI (forward mu C) := by
  intro i k p
  rw [forward_in_chart mu hc C,forward_in_chart mu hc C]
  simp only [map_one,mul_one,Complex.conj_I]
  ring

theorem coefficients_forward (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) (C : MeasurableFrame.Cover) : coefficients (forward mu C)=mu := by
  funext i k p
  exact (forward_in_chart mu hc C i k p.val p.property 1).trans (by simp)

theorem forward_coefficients (F : Field) (hF : AntiI F) (C : MeasurableFrame.Cover) :
    forward (coefficients F) C=F := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  apply (coordinates i k p hp).injective
  change coordinates i k p hp (BeltramiTensor.tensor (coefficients F) C p v)=_
  rw [BeltramiTensor.tensor_in_chart _ (compatible F hF) C i k p hp,
    BeltramiTensor.coordinates_local,reconstruction F hF]

theorem forward_independent (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) (C D : MeasurableFrame.Cover) : forward mu C=forward mu D := by
  funext p
  apply ContinuousLinearMap.ext
  intro v
  change BeltramiTensor.tensor mu C p v=BeltramiTensor.tensor mu D p v
  rw [BeltramiTensor.tensor_independent mu hc C D p]

theorem harmonic_forward (mu : WPHarmonicNorm.LocalFamily)
    (hc : BeltramiEnergy.Compatible mu) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (C : MeasurableFrame.Cover) : Harmonic (forward mu C) rho↔WPHarmonicTensorAdmission.Harmonic mu rho := by
  unfold Harmonic
  rw [coefficients_forward mu hc C]

theorem tangent_nonzero (p : Space) : ∃ v : TangentSpace Ir p,v≠0 := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  refine ⟨(coordinates i k p hp).symm 1,?_⟩
  intro hz
  have h := congrArg (coordinates i k p hp) hz
  exact one_ne_zero (by simpa only [ContinuousLinearEquiv.apply_symm_apply,map_zero] using h)

/-- Some actual nonzero tangent; the metric quotient is later proved independent of it. -/
def unit (p : Space) : TangentSpace Ir p := Classical.choose (tangent_nonzero p)

theorem unit_ne_zero (p : Space) : unit p≠0 := Classical.choose_spec (tangent_nonzero p)

/-- Physical squared scale is an actual metric quotient, not a coefficient definition. -/
def pointNormSq (F : Field) (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p)) (p : Space) : ℝ :=
  g0.g.inner p (F p (unit p)) (F p (unit p))/g0.g.inner p (unit p) (unit p)

def pointNorm (F : Field) (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p)) (p : Space) : ℝ :=
  Real.sqrt (pointNormSq F g0 p)

def wpNormSq (F : Field) (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (μ : Measure Space) : ℝ := ∫ p,pointNormSq F g0 p ∂μ

section Metric
variable (F : Field) (hF : AntiI F) (C : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
include hF hr hbase in
theorem metric_scale (p : Space) (v : TangentSpace Ir p) :
    g0.g.inner p (F p v) (F p v)=‖BeltramiEnergy.selected C (coefficients F) p‖^2*g0.g.inner p v v := by
  have he := congrArg (fun G : Field => G p v) (forward_coefficients F hF C)
  change BeltramiTensor.tensor (coefficients F) C p v=F p v at he
  simpa only [←hbase,he] using
    BeltramiTensor.tensor_norm (coefficients F) (compatible F hF) C rho hr p v

include hF hr hbase in
theorem metric_quotient (p : Space) (v : TangentSpace Ir p) (hv : v≠0) :
    g0.g.inner p (F p v) (F p v)/g0.g.inner p v v=‖BeltramiEnergy.selected C (coefficients F) p‖^2 := by
  rw [metric_scale F hF C rho hr g0 hbase]
  exact mul_div_cancel_right₀ _ (ne_of_gt (g0.g.pos p v hv))

include hF hr hbase in
theorem pointNormSq_eq (p : Space) :
    pointNormSq F g0 p=‖BeltramiEnergy.selected C (coefficients F) p‖^2 :=
  metric_quotient F hF C rho hr g0 hbase p (unit p) (unit_ne_zero p)

include hF hr hbase in
theorem pointNorm_eq (p : Space) : pointNorm F g0 p=‖BeltramiEnergy.selected C (coefficients F) p‖ := by
  rw [pointNorm,pointNormSq_eq F hF C rho hr g0 hbase,Real.sqrt_sq (norm_nonneg _)]

include hF hr hbase in
theorem wpNormSq_eq (μ : Measure Space) :
    wpNormSq F g0 μ=LocalMaximalityWPNorm.wpNormSq μ (BeltramiEnergy.selected C (coefficients F)) := by
  exact integral_congr_ae (ae_of_all μ (pointNormSq_eq F hF C rho hr g0 hbase))
end Metric

section Native
variable (F : Field) (hF : AntiI F) (C : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p,0<rho i k p) (hm : ∀ i k,Measurable (rho i k)) (hH : Harmonic F rho)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : ThinPartAmbientCharts.LocalDisjoint Γ0)
    (ha0 : ThinPartAmbientCharts.AnalyticAction Γ0) (pr0 : ℍ → Space)
    (e0 : ThinPartEmbeddedCollar.Ambient Γ0 ≃ₜ Space)
    (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)
    (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph Ir P ω pr0)
    (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
      (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
    (sys : ℝ) (hsys0 : 0<sys)
    (hsys : ENNReal.ofReal sys≤ThinPartClosedLoops.c1Systole Γ0 h0 ha0)
local notation "μ0" => LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0
include hF hr hpos hH hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_norm_continuous : Continuous (pointNorm F g0) := by
  change Continuous (fun p => pointNorm F g0 p)
  have h := WPHarmonicBoundedness.family_norm_continuous C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
    (coefficients F) (compatible F hF) hH
  simpa only [pointNorm_eq F hF C rho hr g0 hbase] using h

include hF hr hpos hm hH hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_square_integrable : Integrable (pointNormSq F g0) μ0 := by
  change Integrable (fun p => pointNormSq F g0 p) μ0
  have h := WPHarmonicBoundedness.automatic_square_integrable C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys hm
    (coefficients F) (compatible F hF) hH
  simpa only [pointNormSq_eq F hF C rho hr g0 hbase] using h

include hF hr hpos hm hH hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_evaluation (p : Space) : pointNormSq F g0 p*LocalMaximalityWPNorm.evaluationMass sys≤wpNormSq F g0 μ0 := by
  rw [pointNormSq_eq F hF C rho hr g0 hbase,wpNormSq_eq F hF C rho hr g0 hbase]
  exact WPHarmonicBoundedness.automatic_evaluation C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys hm
    (coefficients F) (compatible F hF) hH p

include hF hr hpos hm hH hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_sup_bound : (⨆ p,pointNorm F g0 p)≤LocalMaximalityWPNorm.evaluationConstant sys*Real.sqrt (wpNormSq F g0 μ0) := by
  simp only [pointNorm_eq F hF C rho hr g0 hbase,wpNormSq_eq F hF C rho hr g0 hbase]
  exact WPHarmonicBoundedness.automatic_sup_bound C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys hm
    (coefficients F) (compatible F hF) hH
end Native
end Bolza.WPNativeBeltramiField

run_cmd do
  for n in [
      ``Bolza.WPNativeBeltramiField.Field,
      ``Bolza.WPNativeBeltramiField.tangent_finite,
      ``Bolza.WPNativeBeltramiField.forward,
      ``Bolza.WPNativeBeltramiField.forward_apply,
      ``Bolza.WPNativeBeltramiField.chartMap,
      ``Bolza.WPNativeBeltramiField.coefficients,
      ``Bolza.WPNativeBeltramiField.AntiI,
      ``Bolza.WPNativeBeltramiField.Harmonic,
      ``Bolza.WPNativeBeltramiField.reconstruction,
      ``Bolza.WPNativeBeltramiField.compatible,
      ``Bolza.WPNativeBeltramiField.forward_in_chart,
      ``Bolza.WPNativeBeltramiField.forward_antiI,
      ``Bolza.WPNativeBeltramiField.coefficients_forward,
      ``Bolza.WPNativeBeltramiField.forward_coefficients,
      ``Bolza.WPNativeBeltramiField.forward_independent,
      ``Bolza.WPNativeBeltramiField.harmonic_forward,
      ``Bolza.WPNativeBeltramiField.tangent_nonzero,
      ``Bolza.WPNativeBeltramiField.unit,
      ``Bolza.WPNativeBeltramiField.unit_ne_zero,
      ``Bolza.WPNativeBeltramiField.pointNormSq,
      ``Bolza.WPNativeBeltramiField.pointNorm,
      ``Bolza.WPNativeBeltramiField.wpNormSq,
      ``Bolza.WPNativeBeltramiField.metric_scale,
      ``Bolza.WPNativeBeltramiField.metric_quotient,
      ``Bolza.WPNativeBeltramiField.pointNormSq_eq,
      ``Bolza.WPNativeBeltramiField.pointNorm_eq,
      ``Bolza.WPNativeBeltramiField.wpNormSq_eq,
      ``Bolza.WPNativeBeltramiField.native_norm_continuous,
      ``Bolza.WPNativeBeltramiField.native_square_integrable,
      ``Bolza.WPNativeBeltramiField.native_evaluation,
      ``Bolza.WPNativeBeltramiField.native_sup_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPNativeBeltramiField.Field
#print axioms Bolza.WPNativeBeltramiField.Field
#print Bolza.WPNativeBeltramiField.tangent_finite
#print axioms Bolza.WPNativeBeltramiField.tangent_finite
#print Bolza.WPNativeBeltramiField.forward
#print axioms Bolza.WPNativeBeltramiField.forward
#print Bolza.WPNativeBeltramiField.forward_apply
#print axioms Bolza.WPNativeBeltramiField.forward_apply
#print Bolza.WPNativeBeltramiField.chartMap
#print axioms Bolza.WPNativeBeltramiField.chartMap
#print Bolza.WPNativeBeltramiField.coefficients
#print axioms Bolza.WPNativeBeltramiField.coefficients
#print Bolza.WPNativeBeltramiField.AntiI
#print axioms Bolza.WPNativeBeltramiField.AntiI
#print Bolza.WPNativeBeltramiField.Harmonic
#print axioms Bolza.WPNativeBeltramiField.Harmonic
#print Bolza.WPNativeBeltramiField.reconstruction
#print axioms Bolza.WPNativeBeltramiField.reconstruction
#print Bolza.WPNativeBeltramiField.compatible
#print axioms Bolza.WPNativeBeltramiField.compatible
#print Bolza.WPNativeBeltramiField.forward_in_chart
#print axioms Bolza.WPNativeBeltramiField.forward_in_chart
#print Bolza.WPNativeBeltramiField.forward_antiI
#print axioms Bolza.WPNativeBeltramiField.forward_antiI
#print Bolza.WPNativeBeltramiField.coefficients_forward
#print axioms Bolza.WPNativeBeltramiField.coefficients_forward
#print Bolza.WPNativeBeltramiField.forward_coefficients
#print axioms Bolza.WPNativeBeltramiField.forward_coefficients
#print Bolza.WPNativeBeltramiField.forward_independent
#print axioms Bolza.WPNativeBeltramiField.forward_independent
#print Bolza.WPNativeBeltramiField.harmonic_forward
#print axioms Bolza.WPNativeBeltramiField.harmonic_forward
#print Bolza.WPNativeBeltramiField.tangent_nonzero
#print axioms Bolza.WPNativeBeltramiField.tangent_nonzero
#print Bolza.WPNativeBeltramiField.unit
#print axioms Bolza.WPNativeBeltramiField.unit
#print Bolza.WPNativeBeltramiField.unit_ne_zero
#print axioms Bolza.WPNativeBeltramiField.unit_ne_zero
#print Bolza.WPNativeBeltramiField.pointNormSq
#print axioms Bolza.WPNativeBeltramiField.pointNormSq
#print Bolza.WPNativeBeltramiField.pointNorm
#print axioms Bolza.WPNativeBeltramiField.pointNorm
#print Bolza.WPNativeBeltramiField.wpNormSq
#print axioms Bolza.WPNativeBeltramiField.wpNormSq
#print Bolza.WPNativeBeltramiField.metric_scale
#print axioms Bolza.WPNativeBeltramiField.metric_scale
#print Bolza.WPNativeBeltramiField.metric_quotient
#print axioms Bolza.WPNativeBeltramiField.metric_quotient
#print Bolza.WPNativeBeltramiField.pointNormSq_eq
#print axioms Bolza.WPNativeBeltramiField.pointNormSq_eq
#print Bolza.WPNativeBeltramiField.pointNorm_eq
#print axioms Bolza.WPNativeBeltramiField.pointNorm_eq
#print Bolza.WPNativeBeltramiField.wpNormSq_eq
#print axioms Bolza.WPNativeBeltramiField.wpNormSq_eq
#print Bolza.WPNativeBeltramiField.native_norm_continuous
#print axioms Bolza.WPNativeBeltramiField.native_norm_continuous
#print Bolza.WPNativeBeltramiField.native_square_integrable
#print axioms Bolza.WPNativeBeltramiField.native_square_integrable
#print Bolza.WPNativeBeltramiField.native_evaluation
#print axioms Bolza.WPNativeBeltramiField.native_evaluation
#print Bolza.WPNativeBeltramiField.native_sup_bound
#print axioms Bolza.WPNativeBeltramiField.native_sup_bound
