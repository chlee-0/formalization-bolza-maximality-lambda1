/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeLInfinityAnnihilator
public import Bolza.LocalMaximalityCurveVolume
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeQuadraticPairing
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped Bundle ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas LocalConformalFrame WPNativeBeltramiField
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

theorem conjugate_normalized (q : ℂ) (r : ℝ) : conj (conj q/(r:ℂ))=q/(r:ℂ) := by
  simp only [map_div₀,Complex.conj_conj,Complex.conj_ofReal]
theorem normalized_smul (a q : ℂ) (r : ℝ) : conj (a*q)/(r:ℂ)=conj a*(conj q/(r:ℂ)) := by
  rw [map_mul,mul_div_assoc]
theorem density_cancel (q η : ℂ) (r : ℝ) (hr : r≠0) :
    (r:ℂ)*(η*(q/(r:ℂ)))=η*q := by
  field_simp [Complex.ofReal_ne_zero.mpr hr]
theorem diagonal_density (r : ℝ) (hr : 0≤r) :
    Real.sqrt (Matrix.det (!![r,0;0,r] : Matrix (Fin 2) (Fin 2) ℝ))=r := by
  rw [Matrix.det_fin_two]
  change Real.sqrt (r*r-0*0)=r
  rw [zero_mul,sub_zero,← pow_two,Real.sqrt_sq hr]

section FiberContinuity
variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [TopologicalSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
theorem continuous_add_via (e : E ≃L[ℂ] F) : ContinuousAdd E := by
  refine ⟨?_⟩
  have h := e.symm.continuous.comp
    ((e.continuous.comp continuous_fst).add (e.continuous.comp continuous_snd))
  simpa only [Function.comp_def,Pi.add_apply,← e.map_add,e.symm_apply_apply] using h
theorem continuous_smul_via (e : E ≃L[ℂ] F) : ContinuousSMul ℂ E := by
  refine ⟨?_⟩
  have h : Continuous (fun p : ℂ × E => e.symm (p.1 • e p.2)) := e.symm.continuous.comp
    ((continuous_fst : Continuous (fun p : ℂ × E => p.1)).smul (e.continuous.comp continuous_snd))
  simpa only [Function.comp_def,← e.map_smul,e.symm_apply_apply] using h
end FiberContinuity
local notation "Ic" => 𝓘(ℂ,ℂ)
theorem cotangent_continuous_add (p : Space) : ContinuousAdd (TangentSpace Ic p →L[ℂ] ℂ) := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  let e := (H0ComplexRegularBundle.cotangentTriv i k).continuousLinearEquivAt ℂ p
    (by rw [H0ComplexRegularBundle.cotangentTriv_baseSet];exact hp)
  exact continuous_add_via e
theorem cotangent_continuous_smul (p : Space) : ContinuousSMul ℂ (TangentSpace Ic p →L[ℂ] ℂ) := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  let e := (H0ComplexRegularBundle.cotangentTriv i k).continuousLinearEquivAt ℂ p
    (by rw [H0ComplexRegularBundle.cotangentTriv_baseSet];exact hp)
  exact continuous_smul_via e
/-- Library pointwise group, with actual fiber continuity derived above. -/
def sectionAddGroup : AddCommGroup H0ComplexRegularBundle.RegularTensorSection := by
  letI : ∀ p : Space,ContinuousAdd (TangentSpace Ic p →L[ℂ] ℂ) := cotangent_continuous_add
  letI : ∀ p : Space,ContinuousSMul ℂ (TangentSpace Ic p →L[ℂ] ℂ) := cotangent_continuous_smul
  exact ContMDiffSection.instAddCommGroup
attribute [local instance] sectionAddGroup
/-- Library natural complex action, not transported from a coefficient image. -/
def sectionModule : Module ℂ H0ComplexRegularBundle.RegularTensorSection := by
  letI : ∀ p : Space,ContinuousAdd (TangentSpace Ic p →L[ℂ] ℂ) := cotangent_continuous_add
  letI : ∀ p : Space,ContinuousSMul ℂ (TangentSpace Ic p →L[ℂ] ℂ) := cotangent_continuous_smul
  exact ContMDiffSection.instModule
attribute [local instance] sectionModule
/-- Use the already-derived actual addition before the generic section instance. -/
def sectionAdd : Add H0ComplexRegularBundle.RegularTensorSection := sectionAddGroup.toAdd
attribute [local instance 2000] sectionAdd
/-- Use the already-derived actual output action before the generic section instance. -/
def sectionSmul : SMul ℂ H0ComplexRegularBundle.RegularTensorSection := sectionModule.toSMul
attribute [local instance 2000] sectionSmul
theorem section_add_apply (s t : H0ComplexRegularBundle.RegularTensorSection) (p : Space) :
    (s+t) p=s p+t p := rfl
theorem section_smul_apply (b : ℂ) (s : H0ComplexRegularBundle.RegularTensorSection) (p : Space) :
    (b • s) p=b • s p := rfl
section Regular
open H0ComplexRegularBundle
variable (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
/-- Actual section-module operations on both genuine tensor inputs. -/
theorem coefficient_add (s t : RegularTensorSection) (i : Bool) (k : Kind) (p : Space) :
    coefficientAt (s+t) i k p=coefficientAt s i k p+coefficientAt t i k p := rfl
theorem coefficient_smul (a : ℂ) (s : RegularTensorSection) (i : Bool) (k : Kind) (p : Space) :
    coefficientAt (a • s) i k p=a*coefficientAt s i k p := rfl
/-- Selected actual quadratic coefficient divided by the metric density once. -/
def quadratic (C : MeasurableFrame.Cover) (s : RegularTensorSection) : Space → ℂ :=
  BeltramiEnergy.selected C (fun i k p => coefficientAt s i k p/(rho i k p:ℂ))
theorem quadratic_cell (C : MeasurableFrame.Cover) (s : RegularTensorSection)
    {j : Fin C.n} {p : Space} (hp : p∈C.cell j) :
    quadratic rho C s p=coefficientAt s (C.side j) (C.kind j) p/
      (rho (C.side j) (C.kind j) (C.cellLift j ⟨p,hp⟩):ℂ) :=
  BeltramiEnergy.selected_of_mem C _ hp
variable (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
theorem quadratic_conjugate_output (C : MeasurableFrame.Cover) (s : RegularTensorSection) :
    quadratic rho C s=(fun p => conj (WPNativeLInfinityProjection.output C rho
      (WPNativeLInfinityAnnihilator.regularField rho hr hpos s) p)) := by
  unfold quadratic WPNativeLInfinityProjection.output
  rw [WPNativeLInfinityAnnihilator.regularField_coefficients]
  funext p
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [BeltramiEnergy.selected_of_mem C _ hj,BeltramiEnergy.selected_of_mem C _ hj]
  exact (conjugate_normalized _ _).symm
theorem quadratic_add (C : MeasurableFrame.Cover) (s t : RegularTensorSection) :
    quadratic rho C (s+t)=quadratic rho C s+quadratic rho C t := by
  funext p
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [quadratic_cell rho C _ hj,Pi.add_apply,quadratic_cell rho C _ hj,quadratic_cell rho C _ hj,
    coefficient_add,add_div]
theorem quadratic_smul (C : MeasurableFrame.Cover) (a : ℂ) (s : RegularTensorSection) :
    quadratic rho C (a • s)=a • quadratic rho C s := by
  funext p
  obtain ⟨j,hj⟩ := C.mem_cell p
  rw [quadratic_cell rho C _ hj,Pi.smul_apply,quadratic_cell rho C _ hj,coefficient_smul]
  exact mul_div_assoc _ _ _
theorem regularField_add (s t : RegularTensorSection) :
    WPNativeLInfinityAnnihilator.regularField rho hr hpos (s+t)=
      WPNativeLInfinityAnnihilator.regularField rho hr hpos s+
      WPNativeLInfinityAnnihilator.regularField rho hr hpos t := by
  apply (WPNativeBeltramiComplex.coefficientsAddEquiv rho).injective
  rw [map_add]
  apply Subtype.ext
  change coefficients _=coefficients _+coefficients _
  rw [WPNativeLInfinityAnnihilator.regularField_coefficients,
    WPNativeLInfinityAnnihilator.regularField_coefficients,
    WPNativeLInfinityAnnihilator.regularField_coefficients]
  funext i k p
  simp only [WPDiskHarmonicPullback.localBeltrami,coefficient_add,map_add,Pi.add_apply,add_div]
/-- Same-side normalization is conjugate-linear, not a reflected AW map. -/
theorem regularField_conjugate_smul (a : ℂ) (s : RegularTensorSection) :
    WPNativeLInfinityAnnihilator.regularField rho hr hpos (a • s)=
      conj a • WPNativeLInfinityAnnihilator.regularField rho hr hpos s := by
  apply (WPNativeBeltramiComplex.coefficientsLinearEquiv rho).injective
  apply Subtype.ext
  change coefficients _=coefficients _
  have h := congrArg (fun f : WPNativeBeltramiComplex.families rho => (f : WPHarmonicNorm.LocalFamily))
    ((WPNativeBeltramiComplex.coefficientsLinearEquiv rho).map_smul (conj a)
      (WPNativeLInfinityAnnihilator.regularField rho hr hpos s))
  change coefficients (conj a • WPNativeLInfinityAnnihilator.regularField rho hr hpos s).val=
    conj a • coefficients (WPNativeLInfinityAnnihilator.regularField rho hr hpos s).val at h
  rw [h,WPNativeLInfinityAnnihilator.regularField_coefficients,
    WPNativeLInfinityAnnihilator.regularField_coefficients]
  funext i k p
  simp only [WPDiskHarmonicPullback.localBeltrami,coefficient_smul,Pi.smul_apply,smul_eq_mul]
  exact normalized_smul _ _ _
theorem quadratic_measurable (C : MeasurableFrame.Cover) (s : RegularTensorSection)
    (hm : ∀ i k,Measurable (rho i k)) : Measurable (quadratic rho C s) := by
  apply BeltramiEnergy.selected_measurable
  intro i k
  have hc : Continuous (fun p : FrameRegularity.Patch i k => coefficientAt s i k p) :=
    (H0RegularSectionCoefficients.coefficientAt_regular_on s i k).continuousOn.restrict
  exact hc.measurable.div (Complex.measurable_ofReal.comp (hm i k))
/-- Actual regular-quadratic pairing; no projection appears in its definition. -/
def pairing (C : MeasurableFrame.Cover) (vol : Measure Space)
    (η : Lp ℂ ∞ vol) (s : RegularTensorSection) : ℂ := ∫ p,η p*quadratic rho C s p ∂vol
end Regular
section LocalDensity
variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
theorem inverse_chart_coordinates (i : Bool) (k : Kind) (w v : ℂ)
    (hw : w∈(chart i k).target) :
    coordinates i k ((chart i k).symm w) ((chart i k).map_target hw)
      (mfderiv Ir Ir (chart i k).symm w v)=v := by
  have h := (coordinates i k ((chart i k).symm w) ((chart i k).map_target hw)).apply_symm_apply v
  change coordinates i k ((chart i k).symm w) ((chart i k).map_target hw)
    (mfderiv Ir Ir (chart i k).symm (chart i k ((chart i k).symm w)) v)=v at h
  rw [(chart i k).right_inv hw] at h
  exact h
include hr hbase in
theorem actual_chart_gram (i : Bool) (k : Kind) (w : ℂ) (hw : w∈(chart i k).target) :
    LocalMaximalityCurveVolume.gram g0 (chart i k).symm w=
      !![rho i k ⟨(chart i k).symm w,(chart i k).map_target hw⟩,0;
         0,rho i k ⟨(chart i k).symm w,(chart i k).map_target hw⟩] := by
  ext a b
  change g0.g.inner _ (mfderiv Ir Ir (chart i k).symm w (Complex.orthonormalBasisOneI a))
    (mfderiv Ir Ir (chart i k).symm w (Complex.orthonormalBasisOneI b))=_
  rw [hbase,FrameChange.assembledMetric_in_chart C rho hr i k _ ((chart i k).map_target hw),
    LocalConformalFrame.metric_apply,inverse_chart_coordinates i k w _ hw,inverse_chart_coordinates i k w _ hw,
    Complex.orthonormalBasisOneI.inner_eq_ite]
  fin_cases a <;> fin_cases b <;> simp
include hr hbase hpos in
theorem actual_chart_density (i : Bool) (k : Kind) (w : ℂ) (hw : w∈(chart i k).target) :
    LocalMaximalityCurveVolume.density g0 (chart i k).symm w=
      rho i k ⟨(chart i k).symm w,(chart i k).map_target hw⟩ := by
  rw [LocalMaximalityCurveVolume.density,actual_chart_gram C rho hr g0 hbase i k w hw]
  exact diagonal_density _ (hpos _ _ _).le
include hr hbase hpos in
/-- The actual inverse-chart area density cancels ONE rho denominator. -/
theorem actual_density_cancellation (i : Bool) (k : Kind) (w : ℂ)
    (hw : w∈(chart i k).target) (η : ℂ) (s : H0ComplexRegularBundle.RegularTensorSection) :
    (LocalMaximalityCurveVolume.density g0 (chart i k).symm w:ℂ)*
      (η*(H0ComplexRegularBundle.coefficientAt s i k ((chart i k).symm w)/
        (rho i k ⟨(chart i k).symm w,(chart i k).map_target hw⟩:ℂ)))=
      η*H0ComplexRegularBundle.coefficientAt s i k ((chart i k).symm w) := by
  rw [actual_chart_density C rho hr hpos g0 hbase i k w hw]
  exact density_cancel _ _ _ (ne_of_gt (hpos _ _ _))
end LocalDensity
section Native
variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
    (hm : ∀ i k,Measurable (rho i k))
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
local notation "K" => WPNativeBeltramiComplex.fields rho
local notation "HN" => WPNativeBeltramiComplex.nativeNormedGroup C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "HV" => WPNativeBeltramiComplex.nativeNormedSpace C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "HE" => WPNativeHarmonicProjection.embedding C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "HT" => WPNativeHarmonicProjection.toNativeL2 C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "HP" => WPNativeHarmonicProjection.projection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "OUT" => WPNativeLInfinityProjection.output C rho
local notation "PF" => WPNativeLInfinityProjection.projection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "NI" => WPNativeLInfinityProjection.nativeInclusion g0 Γ0 h0 pr0 e0 ep0 sm0 hg0

local notation "RF" => WPNativeLInfinityAnnihilator.regularField rho hr hpos
local notation "QP" => pairing rho C μ0
local notation "QINF" => WPNativeLInfinityRetraction.coefficientProjection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem integrable_pairing (η : Lp ℂ ∞ μ0) (s : H0ComplexRegularBundle.RegularTensorSection) :
    Integrable (fun p => η p*quadratic rho C s p) μ0 := by
  rw [quadratic_conjugate_output rho hr hpos C s]
  exact WPNativeLInfinityAnnihilator.native_pairing_integrable C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η (RF s)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem pairing_eq_native (η : Lp ℂ ∞ μ0) (s : H0ComplexRegularBundle.RegularTensorSection) :
    QP η s=WPNativeLInfinityAnnihilator.pairing C rho μ0 η (RF s) := by
  unfold pairing WPNativeLInfinityAnnihilator.pairing
  rw [quadratic_conjugate_output rho hr hpos C s]
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem quadratic_tests_iff_kernel (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    (∀ s : H0ComplexRegularBundle.RegularTensorSection,QP η s=0) ↔ PF η=0 := by
  letI := HN
  letI := HV
  rw [← WPNativeLInfinityAnnihilator.annihilator_iff_projection_zero C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,
    WPNativeLInfinityAnnihilator.annihilator_iff_regular_tests C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  simp_rw [pairing_eq_native C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem residual_pairing_zero (η : Lp ℂ ∞ μ0) (s : H0ComplexRegularBundle.RegularTensorSection) : letI := HN;letI := HV;
    QP (η-QINF η) s=0 := by
  letI := HN
  letI := HV
  rw [pairing_eq_native C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  exact WPNativeLInfinityAnnihilator.residual_annihilates C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η (RF s)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem pairing_add_left (η ξ : Lp ℂ ∞ μ0) (s : H0ComplexRegularBundle.RegularTensorSection) :
    QP (η+ξ) s=QP η s+QP ξ s := by
  calc
    QP (η+ξ) s=(∫ p,η p*quadratic rho C s p+ξ p*quadratic rho C s p ∂μ0) := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add η ξ] with p hp
      simp only [hp,Pi.add_apply,add_mul]
    _ = _ := integral_add (integrable_pairing C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η s) (integrable_pairing C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys ξ s)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem pairing_smul_left (a : ℂ) (η : Lp ℂ ∞ μ0) (s : H0ComplexRegularBundle.RegularTensorSection) :
    QP (a • η) s=a*QP η s := by
  change (∫ p,(a • η) p*quadratic rho C s p ∂μ0)=a*(∫ p,η p*quadratic rho C s p ∂μ0)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_smul a η] with p hp
  simp only [hp,Pi.smul_apply,smul_eq_mul,mul_assoc]
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem pairing_add_right (η : Lp ℂ ∞ μ0) (s t : H0ComplexRegularBundle.RegularTensorSection) :
    QP η (s+t)=QP η s+QP η t := by
  unfold pairing
  rw [quadratic_add rho C s t]
  simp_rw [Pi.add_apply,mul_add]
  exact integral_add (integrable_pairing C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η s) (integrable_pairing C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η t)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem pairing_smul_right (a : ℂ) (η : Lp ℂ ∞ μ0) (s : H0ComplexRegularBundle.RegularTensorSection) :
    QP η (a • s)=a*QP η s := by
  unfold pairing
  rw [quadratic_smul rho C a s]
  simp only [Pi.smul_apply,smul_eq_mul]
  calc
    (∫ p,η p*(a*quadratic rho C s p) ∂μ0)=(∫ p,a*(η p*quadratic rho C s p) ∂μ0) :=
      integral_congr_ae (ae_of_all μ0 (fun p => by ring))
    _ = _ := integral_const_mul _ _
/-- Actual complex bilinear pairing; no norm is assigned to the tensor-section space. -/
def bilinear : Lp ℂ ∞ μ0 →ₗ[ℂ] H0ComplexRegularBundle.RegularTensorSection →ₗ[ℂ] ℂ where
  toFun η := {
    toFun := QP η
    map_add' := pairing_add_right C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η
    map_smul' := by
      intro a s
      change QP η (a • s)=a*QP η s
      exact pairing_smul_right C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys a η s }
  map_add' := by
    intro η ξ
    apply LinearMap.ext
    intro s
    exact pairing_add_left C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η ξ s
  map_smul' := by
    intro a η
    apply LinearMap.ext
    intro s
    change QP (a • η) s=a*QP η s
    exact pairing_smul_left C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys a η s
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem norm_pairing_bound (η : Lp ℂ ∞ μ0) (s : H0ComplexRegularBundle.RegularTensorSection) : letI := HN;letI := HV;
    ‖QP η s‖≤(Real.sqrt (μ0 Set.univ).toReal*‖η‖)*‖RF s‖ := by
  letI := HN
  letI := HV
  rw [pairing_eq_native C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,WPNativeLInfinityAnnihilator.native_pairing_inner C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  have h := norm_inner_le_norm (𝕜 := ℂ) (HE (RF s)) (NI η)
  rw [(HE).norm_map] at h
  exact h.trans (by
    have hh := mul_le_mul_of_nonneg_left
      (WPNativeLInfinityProjection.nativeInclusion_bound g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 η) (norm_nonneg (RF s))
    simpa only [mul_comm] using hh)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem integrable_actual_area (η : Lp ℂ ∞ μ0) (s : H0ComplexRegularBundle.RegularTensorSection) :
    Integrable (fun p => η p*quadratic rho C s p) (LocalMaximalityCurveModelVolume.realAtlasVolume g0) := by
  have h := integrable_pairing C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η s
  exact Eq.mp (congrArg (fun vol : Measure Space =>
    Integrable (fun p => η p*quadratic rho C s p) vol)
    (LocalMaximalityCurveDensityTransport.sourceVolume_eq_native g0 Γ0 h0 pr0 e0 ep0 sm0 hg0)) h
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem pairing_actual_area (η : Lp ℂ ∞ μ0) (s : H0ComplexRegularBundle.RegularTensorSection) :
    QP η s=∫ p,η p*quadratic rho C s p ∂(LocalMaximalityCurveModelVolume.realAtlasVolume g0) := by
  unfold pairing
  exact congrArg (fun vol : Measure Space => ∫ p,η p*quadratic rho C s p ∂vol)
    (LocalMaximalityCurveDensityTransport.sourceVolume_eq_native g0 Γ0 h0 pr0 e0 ep0 sm0 hg0)
end Native
end Bolza.WPNativeQuadraticPairing

run_cmd do
  for n in [
      ``Bolza.WPNativeQuadraticPairing.conjugate_normalized,
      ``Bolza.WPNativeQuadraticPairing.normalized_smul,
      ``Bolza.WPNativeQuadraticPairing.density_cancel,
      ``Bolza.WPNativeQuadraticPairing.diagonal_density,
      ``Bolza.WPNativeQuadraticPairing.continuous_add_via,
      ``Bolza.WPNativeQuadraticPairing.continuous_smul_via,
      ``Bolza.WPNativeQuadraticPairing.cotangent_continuous_add,
      ``Bolza.WPNativeQuadraticPairing.cotangent_continuous_smul,
      ``Bolza.WPNativeQuadraticPairing.sectionAddGroup,
      ``Bolza.WPNativeQuadraticPairing.sectionModule,
      ``Bolza.WPNativeQuadraticPairing.sectionAdd,
      ``Bolza.WPNativeQuadraticPairing.sectionSmul,
      ``Bolza.WPNativeQuadraticPairing.section_add_apply,
      ``Bolza.WPNativeQuadraticPairing.section_smul_apply,
      ``Bolza.WPNativeQuadraticPairing.coefficient_add,
      ``Bolza.WPNativeQuadraticPairing.coefficient_smul,
      ``Bolza.WPNativeQuadraticPairing.quadratic,
      ``Bolza.WPNativeQuadraticPairing.quadratic_cell,
      ``Bolza.WPNativeQuadraticPairing.quadratic_conjugate_output,
      ``Bolza.WPNativeQuadraticPairing.quadratic_add,
      ``Bolza.WPNativeQuadraticPairing.quadratic_smul,
      ``Bolza.WPNativeQuadraticPairing.regularField_add,
      ``Bolza.WPNativeQuadraticPairing.regularField_conjugate_smul,
      ``Bolza.WPNativeQuadraticPairing.quadratic_measurable,
      ``Bolza.WPNativeQuadraticPairing.pairing,
      ``Bolza.WPNativeQuadraticPairing.inverse_chart_coordinates,
      ``Bolza.WPNativeQuadraticPairing.actual_chart_gram,
      ``Bolza.WPNativeQuadraticPairing.actual_chart_density,
      ``Bolza.WPNativeQuadraticPairing.actual_density_cancellation,
      ``Bolza.WPNativeQuadraticPairing.integrable_pairing,
      ``Bolza.WPNativeQuadraticPairing.pairing_eq_native,
      ``Bolza.WPNativeQuadraticPairing.quadratic_tests_iff_kernel,
      ``Bolza.WPNativeQuadraticPairing.residual_pairing_zero,
      ``Bolza.WPNativeQuadraticPairing.pairing_add_left,
      ``Bolza.WPNativeQuadraticPairing.pairing_smul_left,
      ``Bolza.WPNativeQuadraticPairing.pairing_add_right,
      ``Bolza.WPNativeQuadraticPairing.pairing_smul_right,
      ``Bolza.WPNativeQuadraticPairing.bilinear,
      ``Bolza.WPNativeQuadraticPairing.norm_pairing_bound,
      ``Bolza.WPNativeQuadraticPairing.integrable_actual_area,
      ``Bolza.WPNativeQuadraticPairing.pairing_actual_area] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeQuadraticPairing.conjugate_normalized
#print axioms Bolza.WPNativeQuadraticPairing.conjugate_normalized
#print Bolza.WPNativeQuadraticPairing.normalized_smul
#print axioms Bolza.WPNativeQuadraticPairing.normalized_smul
#print Bolza.WPNativeQuadraticPairing.density_cancel
#print axioms Bolza.WPNativeQuadraticPairing.density_cancel
#print Bolza.WPNativeQuadraticPairing.diagonal_density
#print axioms Bolza.WPNativeQuadraticPairing.diagonal_density
#print Bolza.WPNativeQuadraticPairing.continuous_add_via
#print axioms Bolza.WPNativeQuadraticPairing.continuous_add_via
#print Bolza.WPNativeQuadraticPairing.continuous_smul_via
#print axioms Bolza.WPNativeQuadraticPairing.continuous_smul_via
#print Bolza.WPNativeQuadraticPairing.cotangent_continuous_add
#print axioms Bolza.WPNativeQuadraticPairing.cotangent_continuous_add
#print Bolza.WPNativeQuadraticPairing.cotangent_continuous_smul
#print axioms Bolza.WPNativeQuadraticPairing.cotangent_continuous_smul
#print Bolza.WPNativeQuadraticPairing.sectionAddGroup
#print axioms Bolza.WPNativeQuadraticPairing.sectionAddGroup
#print Bolza.WPNativeQuadraticPairing.sectionModule
#print axioms Bolza.WPNativeQuadraticPairing.sectionModule
#print Bolza.WPNativeQuadraticPairing.sectionAdd
#print axioms Bolza.WPNativeQuadraticPairing.sectionAdd
#print Bolza.WPNativeQuadraticPairing.sectionSmul
#print axioms Bolza.WPNativeQuadraticPairing.sectionSmul
#print Bolza.WPNativeQuadraticPairing.section_add_apply
#print axioms Bolza.WPNativeQuadraticPairing.section_add_apply
#print Bolza.WPNativeQuadraticPairing.section_smul_apply
#print axioms Bolza.WPNativeQuadraticPairing.section_smul_apply
#print Bolza.WPNativeQuadraticPairing.coefficient_add
#print axioms Bolza.WPNativeQuadraticPairing.coefficient_add
#print Bolza.WPNativeQuadraticPairing.coefficient_smul
#print axioms Bolza.WPNativeQuadraticPairing.coefficient_smul
#print Bolza.WPNativeQuadraticPairing.quadratic
#print axioms Bolza.WPNativeQuadraticPairing.quadratic
#print Bolza.WPNativeQuadraticPairing.quadratic_cell
#print axioms Bolza.WPNativeQuadraticPairing.quadratic_cell
#print Bolza.WPNativeQuadraticPairing.quadratic_conjugate_output
#print axioms Bolza.WPNativeQuadraticPairing.quadratic_conjugate_output
#print Bolza.WPNativeQuadraticPairing.quadratic_add
#print axioms Bolza.WPNativeQuadraticPairing.quadratic_add
#print Bolza.WPNativeQuadraticPairing.quadratic_smul
#print axioms Bolza.WPNativeQuadraticPairing.quadratic_smul
#print Bolza.WPNativeQuadraticPairing.regularField_add
#print axioms Bolza.WPNativeQuadraticPairing.regularField_add
#print Bolza.WPNativeQuadraticPairing.regularField_conjugate_smul
#print axioms Bolza.WPNativeQuadraticPairing.regularField_conjugate_smul
#print Bolza.WPNativeQuadraticPairing.quadratic_measurable
#print axioms Bolza.WPNativeQuadraticPairing.quadratic_measurable
#print Bolza.WPNativeQuadraticPairing.pairing
#print axioms Bolza.WPNativeQuadraticPairing.pairing
#print Bolza.WPNativeQuadraticPairing.inverse_chart_coordinates
#print axioms Bolza.WPNativeQuadraticPairing.inverse_chart_coordinates
#print Bolza.WPNativeQuadraticPairing.actual_chart_gram
#print axioms Bolza.WPNativeQuadraticPairing.actual_chart_gram
#print Bolza.WPNativeQuadraticPairing.actual_chart_density
#print axioms Bolza.WPNativeQuadraticPairing.actual_chart_density
#print Bolza.WPNativeQuadraticPairing.actual_density_cancellation
#print axioms Bolza.WPNativeQuadraticPairing.actual_density_cancellation
#print Bolza.WPNativeQuadraticPairing.integrable_pairing
#print axioms Bolza.WPNativeQuadraticPairing.integrable_pairing
#print Bolza.WPNativeQuadraticPairing.pairing_eq_native
#print axioms Bolza.WPNativeQuadraticPairing.pairing_eq_native
#print Bolza.WPNativeQuadraticPairing.quadratic_tests_iff_kernel
#print axioms Bolza.WPNativeQuadraticPairing.quadratic_tests_iff_kernel
#print Bolza.WPNativeQuadraticPairing.residual_pairing_zero
#print axioms Bolza.WPNativeQuadraticPairing.residual_pairing_zero
#print Bolza.WPNativeQuadraticPairing.pairing_add_left
#print axioms Bolza.WPNativeQuadraticPairing.pairing_add_left
#print Bolza.WPNativeQuadraticPairing.pairing_smul_left
#print axioms Bolza.WPNativeQuadraticPairing.pairing_smul_left
#print Bolza.WPNativeQuadraticPairing.pairing_add_right
#print axioms Bolza.WPNativeQuadraticPairing.pairing_add_right
#print Bolza.WPNativeQuadraticPairing.pairing_smul_right
#print axioms Bolza.WPNativeQuadraticPairing.pairing_smul_right
#print Bolza.WPNativeQuadraticPairing.bilinear
#print axioms Bolza.WPNativeQuadraticPairing.bilinear
#print Bolza.WPNativeQuadraticPairing.norm_pairing_bound
#print axioms Bolza.WPNativeQuadraticPairing.norm_pairing_bound
#print Bolza.WPNativeQuadraticPairing.integrable_actual_area
#print axioms Bolza.WPNativeQuadraticPairing.integrable_actual_area
#print Bolza.WPNativeQuadraticPairing.pairing_actual_area
#print axioms Bolza.WPNativeQuadraticPairing.pairing_actual_area
