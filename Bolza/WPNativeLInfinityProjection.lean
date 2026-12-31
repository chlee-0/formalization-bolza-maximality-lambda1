/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeAmbientHilbert
public import Bolza.LocalMaximalityWPChart
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeLInfinityProjection
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas LocalConformalFrame WPNativeBeltramiField
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
section Inclusion
variable {X : Type*} [MeasurableSpace X] (vol : Measure X)

theorem input_norm (f : Lp ℂ ∞ vol) : eLpNorm f ∞ vol=ENNReal.ofReal ‖f‖ := by
  rw [← Lp.enorm_def, ofReal_norm]

theorem input_bound (f : Lp ℂ ∞ vol) : ∀ᵐ x ∂vol,‖f x‖≤‖f‖ := by
  have h := ae_le_eLpNormEssSup (f := (f : X → ℂ)) (μ := vol)
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f),input_norm] at h
  filter_upwards [h] with x hx
  exact (ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)).mp (by simpa only [ofReal_norm] using hx)

variable [IsFiniteMeasure vol]
def toL2 (f : Lp ℂ ∞ vol) : Lp ℂ 2 vol :=
  ((Lp.memLp f).mono_exponent (by simp)).toLp f

theorem toL2_ae (f : Lp ℂ ∞ vol) : (toL2 vol f : X → ℂ)=ᵐ[vol] f :=
  MemLp.coeFn_toLp _

def inclusionLinear : Lp ℂ ∞ vol →ₗ[ℂ] Lp ℂ 2 vol where
  toFun := toL2 vol
  map_add' f g := by
    apply Lp.ext
    filter_upwards [toL2_ae vol (f+g),Lp.coeFn_add f g,
      Lp.coeFn_add (toL2 vol f) (toL2 vol g),toL2_ae vol f,toL2_ae vol g] with x ha hb hc hd he
    change (toL2 vol (f+g)) x=((toL2 vol f)+(toL2 vol g)) x
    rw [ha,hb,hc]
    change f x+g x=(toL2 vol f) x+(toL2 vol g) x
    rw [hd,he]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [toL2_ae vol (a • f),Lp.coeFn_smul a f,
      Lp.coeFn_smul a (toL2 vol f),toL2_ae vol f] with x ha hb hc hd
    change (toL2 vol (a • f)) x=(a • toL2 vol f) x
    rw [ha,hb,hc]
    change a*f x=a*(toL2 vol f) x
    rw [hd]

theorem toL2_bound (f : Lp ℂ ∞ vol) :
    ‖toL2 vol f‖≤Real.sqrt (vol Set.univ).toReal*‖f‖ := by
  have h := Lp.norm_le_of_ae_bound (f := toL2 vol f) (norm_nonneg f) (by
    filter_upwards [toL2_ae vol f,input_bound vol f] with x hx hb
    simpa only [hx] using hb)
  change ‖toL2 vol f‖≤(vol Set.univ).toReal ^ (2:ℝ≥0∞).toReal⁻¹*‖f‖ at h
  simpa only [ENNReal.toReal_ofNat, one_div, Real.sqrt_eq_rpow] using h

def inclusion : Lp ℂ ∞ vol →L[ℂ] Lp ℂ 2 vol :=
  (inclusionLinear vol).mkContinuous (Real.sqrt (vol Set.univ).toReal) (toL2_bound vol)

theorem inclusion_ae (f : Lp ℂ ∞ vol) : (inclusion vol f : X → ℂ)=ᵐ[vol] f := toL2_ae vol f

theorem inclusion_integral (f : Lp ℂ ∞ vol) :
    ‖inclusion vol f‖=Real.sqrt (∫ x,‖f x‖^2 ∂vol) := by
  have hn : ‖inclusion vol f‖^2=∫ x,‖f x‖^2 ∂vol := by
    rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [inclusion_ae vol f] with x hx
    rw [hx]
  rw [← hn,Real.sqrt_sq (norm_nonneg _)]

omit [IsFiniteMeasure vol] in
theorem residual_integrable (x y z : Lp ℂ 2 vol) (f g h : X → ℂ)
    (hx : (x : X → ℂ)=ᵐ[vol] f) (hy : (y : X → ℂ)=ᵐ[vol] g)
    (hz : (z : X → ℂ)=ᵐ[vol] h) :
    Integrable (fun p => (f p-g p)*conj (h p)) vol := by
  apply (L2.integrable_inner z (x-y)).congr
  filter_upwards [hx,hy,hz,Lp.coeFn_sub x y] with p hp hq hr hs
  simp only [RCLike.inner_apply',hs,Pi.sub_apply,hp,hq,hr,mul_comm]

omit [IsFiniteMeasure vol] in
theorem residual_integral (x y z : Lp ℂ 2 vol) (f g h : X → ℂ)
    (hx : (x : X → ℂ)=ᵐ[vol] f) (hy : (y : X → ℂ)=ᵐ[vol] g)
    (hz : (z : X → ℂ)=ᵐ[vol] h) (ho : inner ℂ z (x-y)=0) :
    (∫ p,(f p-g p)*conj (h p) ∂vol)=0 := by
  rw [L2.inner_def] at ho
  rw [← ho]
  apply integral_congr_ae
  filter_upwards [hx,hy,hz,Lp.coeFn_sub x y] with p hp hq hr hs
  simp only [RCLike.inner_apply',hs,Pi.sub_apply,hp,hq,hr,mul_comm]
end Inclusion
section Input
variable (C : MeasurableFrame.Cover) (vol : Measure Space)
def coefficientFamily (η : Lp ℂ ∞ vol) : WPHarmonicNorm.LocalFamily :=
  WPNativeAmbientL2.family C η

def actualField (η : Lp ℂ ∞ vol) : Field := WPNativeAmbientL2.fromFunction C η

theorem coefficientFamily_actual (η : Lp ℂ ∞ vol) :
    coefficients (actualField C vol η)=coefficientFamily C vol η :=
  WPNativeAmbientL2.coefficients_fromFunction C η

theorem actualField_antiI (η : Lp ℂ ∞ vol) : AntiI (actualField C vol η) :=
  WPNativeAmbientL2.fromFunction_antiI C η

theorem coefficientFamily_compatible (η : Lp ℂ ∞ vol) :
    BeltramiEnergy.Compatible (coefficientFamily C vol η) := WPNativeAmbientL2.family_compatible C η

theorem coefficientFamily_measurable (η : Lp ℂ ∞ vol) (i : Bool) (k : Kind) :
    Measurable (coefficientFamily C vol η i k) :=
  WPNativeAmbientL2.family_measurable C η (Lp.stronglyMeasurable η).measurable i k

theorem selected_recovery (η : Lp ℂ ∞ vol) :
    LocalMaximalityWPChart.nativeInput C (coefficientFamily C vol) η=(η : Space → ℂ) :=
  WPNativeAmbientL2.selected_family C η

theorem selected_input (η : Lp ℂ ∞ vol) :
    AEStronglyMeasurable (LocalMaximalityWPChart.nativeInput C (coefficientFamily C vol) η) vol ∧
      ∀ᵐ p ∂vol,‖LocalMaximalityWPChart.nativeInput C (coefficientFamily C vol) η p‖≤‖η‖ := by
  rw [selected_recovery]
  exact ⟨Lp.aestronglyMeasurable η,input_bound vol η⟩

theorem selected_scalar (a : ℂ) (η : Lp ℂ ∞ vol) :
    LocalMaximalityWPChart.nativeInput C (coefficientFamily C vol) (a • η)=ᵐ[vol]
      (fun p => a*LocalMaximalityWPChart.nativeInput C (coefficientFamily C vol) η p) := by
  simp only [selected_recovery]
  exact Lp.coeFn_smul a η

theorem selected_add (η ζ : Lp ℂ ∞ vol) :
    LocalMaximalityWPChart.nativeInput C (coefficientFamily C vol) (η+ζ)=ᵐ[vol]
      (fun p => LocalMaximalityWPChart.nativeInput C (coefficientFamily C vol) η p+
        LocalMaximalityWPChart.nativeInput C (coefficientFamily C vol) ζ p) := by
  simp only [selected_recovery]
  exact Lp.coeFn_add η ζ

theorem selected_norm (η : Lp ℂ ∞ vol) :
    eLpNorm (LocalMaximalityWPChart.nativeInput C (coefficientFamily C vol) η) ∞ vol=ENNReal.ofReal ‖η‖ := by
  rw [selected_recovery]
  exact input_norm vol η

/-- Genuine weighted holomorphy on the reconstructed actual ALL-chart family. -/
def ScalarHarmonic (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (v : Space → ℂ) : Prop :=
  WPHarmonicTensorAdmission.Harmonic (WPNativeAmbientL2.family C v) rho

def scalarField (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (v : Space → ℂ)
    (hv : ScalarHarmonic C rho v) : WPNativeBeltramiComplex.fields rho :=
  ⟨WPNativeAmbientL2.fromFunction C v,WPNativeAmbientL2.fromFunction_antiI C v,by
    change WPHarmonicTensorAdmission.Harmonic (coefficients (WPNativeAmbientL2.fromFunction C v)) rho
    rw [WPNativeAmbientL2.coefficients_fromFunction]
    exact hv⟩

def output (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (F : WPNativeBeltramiComplex.fields rho) : Space → ℂ :=
  BeltramiEnergy.selected C (coefficients F.val)

theorem output_harmonic (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (F : WPNativeBeltramiComplex.fields rho) : ScalarHarmonic C rho (output C rho F) := by
  change WPHarmonicTensorAdmission.Harmonic (WPNativeAmbientL2.family C
    (BeltramiEnergy.selected C (coefficients F.val))) rho
  rw [WPNativeAmbientL2.family_selected C _ (compatible F.val F.property.1)]
  exact F.property.2

theorem output_scalarField (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (v : Space → ℂ) (hv : ScalarHarmonic C rho v) : output C rho (scalarField C rho v hv)=v :=
  WPNativeAmbientL2.selected_fromFunction C v
end Input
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
local notation "AN" => WPNativeAmbientHilbert.quotientNorm C rho hr g0 hbase μ0
local notation "AM" => WPNativeAmbientHilbert.quotientModule C rho hr g0 hbase μ0
local notation "AV" => WPNativeAmbientHilbert.quotientNormedSpace C rho hr g0 hbase μ0
local notation "AE" => WPNativeAmbientHilbert.scalarIsometry C rho hr g0 hbase μ0
local notation "PI" => WPNativeAmbientHilbert.projection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
/-- Finite volume is proved for this SAME actual native measure. -/
def nativeInclusion : Lp ℂ ∞ μ0 →L[ℂ] Lp ℂ 2 μ0 := by
  letI := LocalMaximalityWPNorm.native_finite g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  exact inclusion μ0
local notation "NI" => nativeInclusion g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
include ep0 sm0 hg0 in
theorem nativeInclusion_ae (η : Lp ℂ ∞ μ0) : (NI η : Space → ℂ)=ᵐ[μ0] η := by
  letI := LocalMaximalityWPNorm.native_finite g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  exact inclusion_ae μ0 η
include ep0 sm0 hg0 in
theorem nativeInclusion_bound (η : Lp ℂ ∞ μ0) :
    ‖NI η‖≤Real.sqrt (μ0 Set.univ).toReal*‖η‖ := by
  letI := LocalMaximalityWPNorm.native_finite g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  exact toL2_bound μ0 η
include ep0 sm0 hg0 in
theorem nativeInclusion_integral (η : Lp ℂ ∞ μ0) :
    ‖NI η‖=LocalMaximalityWPNorm.wpNorm μ0 (η : Space → ℂ) := by
  letI := LocalMaximalityWPNorm.native_finite g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  exact inclusion_integral μ0 η

/-- The accepted intrinsic projection composed with its actual scalar inverse and the finite-volume inclusion. -/
def projection : letI := HN;letI := HV;Lp ℂ ∞ μ0 →L[ℂ] K := by
  letI := AN
  letI := AM
  letI := AV
  letI := HN
  letI := HV
  exact (PI).comp ((AE).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp NI)
local notation "PO" => projection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_scalar (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;PO η=HP (NI η) := by
  letI := AN
  letI := AM
  letI := AV
  letI := HN
  letI := HV
  change HP ((AE) ((AE).symm (NI η)))=HP (NI η)
  rw [(AE).apply_symm_apply]
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_harmonic (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    ScalarHarmonic C rho (output C rho (PO η)) := by
  letI := HN
  letI := HV
  exact output_harmonic C rho _
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_bound (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    ‖PO η‖≤LocalMaximalityWPNorm.wpNorm μ0
      (LocalMaximalityWPChart.nativeInput C (coefficientFamily C μ0) η) := by
  letI := HN
  letI := HV
  rw [projection_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,selected_recovery,← nativeInclusion_integral g0 Γ0 h0 pr0 e0 ep0 sm0 hg0]
  exact WPNativeHarmonicProjection.projection_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (NI η)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_Linfinity_bound (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    ‖PO η‖≤Real.sqrt (μ0 Set.univ).toReal*‖η‖ := by
  letI := HN
  letI := HV
  rw [projection_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  exact (WPNativeHarmonicProjection.projection_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (NI η)).trans
    (nativeInclusion_bound g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 η)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem output_native_norm (F : K) : letI := HN;
    ‖F‖=Real.sqrt (∫ p,‖output C rho F p‖^2 ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0) := by
  letI := HN
  rw [WPNativeBeltramiComplex.norm_native_wp C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,
    WPNativeBeltramiField.wpNormSq_eq F.val F.property.1 C rho hr g0 hbase,
    LocalMaximalityWPNorm.native_wpNormSq g0 Γ0 h0 pr0 e0 ep0 sm0 hg0]
  rfl
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem scalarField_L2_ae (v : Space → ℂ) (hv : ScalarHarmonic C rho v) :
    (HT (scalarField C rho v hv) : Space → ℂ)=ᵐ[μ0] v := by
  have h := WPNativeHarmonicProjection.toNativeL2_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (scalarField C rho v hv)
  exact h.trans (Eventually.of_forall (congrFun (output_scalarField C rho v hv)))
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem scalarHarmonic_memLp (v : Space → ℂ) (hv : ScalarHarmonic C rho v) : MemLp v 2 μ0 :=
  MemLp.ae_eq (scalarField_L2_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys v hv)
    (Lp.memLp (HT (scalarField C rho v hv)))
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_identity (η : Lp ℂ ∞ μ0)
    (hη : ScalarHarmonic C rho (η : Space → ℂ)) : letI := HN;letI := HV;
    (PO η).val=(WPNativeAmbientL2.fromFunction C η) := by
  letI := HN
  letI := HV
  have he : NI η=HE (scalarField C rho η hη) := by
    apply Lp.ext
    exact (nativeInclusion_ae g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 η).trans (scalarField_L2_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η hη).symm
  rw [projection_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,he,WPNativeHarmonicProjection.projection_image C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  rfl
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_orthogonal (η : Lp ℂ ∞ μ0) (v : Space → ℂ) (hv : ScalarHarmonic C rho v) :
    letI := HN;letI := HV;
    Integrable (fun p =>
      (LocalMaximalityWPChart.nativeInput C (coefficientFamily C μ0) η p-output C rho (PO η) p)*conj (v p)) μ0 ∧
    (∫ p,(LocalMaximalityWPChart.nativeInput C (coefficientFamily C μ0) η p-output C rho (PO η) p)*conj (v p) ∂μ0)=0 := by
  letI := HN
  letI := HV
  let y := HT (PO η)
  let z := HT (scalarField C rho v hv)
  have hx := nativeInclusion_ae g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 η
  have hy := WPNativeHarmonicProjection.toNativeL2_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (PO η)
  have hz := scalarField_L2_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys v hv
  have ho : inner ℂ z (NI η-y)=0 := by
    have h := WPNativeHarmonicProjection.projection_residual C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (NI η)
    have h' := ((HE).toLinearMap.range.mem_orthogonal' _).mp h
      (HE (scalarField C rho v hv)) ⟨scalarField C rho v hv,rfl⟩
    rw [← projection_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys] at h'
    simpa only [WPNativeHarmonicProjection.embedding_apply] using (inner_eq_zero_symm.mp h')
  rw [selected_recovery]
  exact ⟨residual_integrable μ0 (NI η) y z η (output C rho (PO η)) v hx hy hz,
    residual_integral μ0 (NI η) y z η (output C rho (PO η)) v hx hy hz ho⟩
end Native
end Bolza.WPNativeLInfinityProjection

run_cmd do
  for n in [
      ``Bolza.WPNativeLInfinityProjection.input_norm,
      ``Bolza.WPNativeLInfinityProjection.input_bound,
      ``Bolza.WPNativeLInfinityProjection.toL2,
      ``Bolza.WPNativeLInfinityProjection.toL2_ae,
      ``Bolza.WPNativeLInfinityProjection.inclusionLinear,
      ``Bolza.WPNativeLInfinityProjection.toL2_bound,
      ``Bolza.WPNativeLInfinityProjection.inclusion,
      ``Bolza.WPNativeLInfinityProjection.inclusion_ae,
      ``Bolza.WPNativeLInfinityProjection.inclusion_integral,
      ``Bolza.WPNativeLInfinityProjection.residual_integrable,
      ``Bolza.WPNativeLInfinityProjection.residual_integral,
      ``Bolza.WPNativeLInfinityProjection.coefficientFamily,
      ``Bolza.WPNativeLInfinityProjection.actualField,
      ``Bolza.WPNativeLInfinityProjection.coefficientFamily_actual,
      ``Bolza.WPNativeLInfinityProjection.actualField_antiI,
      ``Bolza.WPNativeLInfinityProjection.coefficientFamily_compatible,
      ``Bolza.WPNativeLInfinityProjection.coefficientFamily_measurable,
      ``Bolza.WPNativeLInfinityProjection.selected_recovery,
      ``Bolza.WPNativeLInfinityProjection.selected_input,
      ``Bolza.WPNativeLInfinityProjection.selected_scalar,
      ``Bolza.WPNativeLInfinityProjection.selected_add,
      ``Bolza.WPNativeLInfinityProjection.selected_norm,
      ``Bolza.WPNativeLInfinityProjection.ScalarHarmonic,
      ``Bolza.WPNativeLInfinityProjection.scalarField,
      ``Bolza.WPNativeLInfinityProjection.output,
      ``Bolza.WPNativeLInfinityProjection.output_harmonic,
      ``Bolza.WPNativeLInfinityProjection.output_scalarField,
      ``Bolza.WPNativeLInfinityProjection.nativeInclusion,
      ``Bolza.WPNativeLInfinityProjection.nativeInclusion_ae,
      ``Bolza.WPNativeLInfinityProjection.nativeInclusion_bound,
      ``Bolza.WPNativeLInfinityProjection.nativeInclusion_integral,
      ``Bolza.WPNativeLInfinityProjection.projection,
      ``Bolza.WPNativeLInfinityProjection.projection_scalar,
      ``Bolza.WPNativeLInfinityProjection.projection_harmonic,
      ``Bolza.WPNativeLInfinityProjection.projection_bound,
      ``Bolza.WPNativeLInfinityProjection.projection_Linfinity_bound,
      ``Bolza.WPNativeLInfinityProjection.output_native_norm,
      ``Bolza.WPNativeLInfinityProjection.scalarField_L2_ae,
      ``Bolza.WPNativeLInfinityProjection.scalarHarmonic_memLp,
      ``Bolza.WPNativeLInfinityProjection.projection_identity,
      ``Bolza.WPNativeLInfinityProjection.projection_orthogonal] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeLInfinityProjection.input_norm
#print axioms Bolza.WPNativeLInfinityProjection.input_norm
#print Bolza.WPNativeLInfinityProjection.input_bound
#print axioms Bolza.WPNativeLInfinityProjection.input_bound
#print Bolza.WPNativeLInfinityProjection.toL2
#print axioms Bolza.WPNativeLInfinityProjection.toL2
#print Bolza.WPNativeLInfinityProjection.toL2_ae
#print axioms Bolza.WPNativeLInfinityProjection.toL2_ae
#print Bolza.WPNativeLInfinityProjection.inclusionLinear
#print axioms Bolza.WPNativeLInfinityProjection.inclusionLinear
#print Bolza.WPNativeLInfinityProjection.toL2_bound
#print axioms Bolza.WPNativeLInfinityProjection.toL2_bound
#print Bolza.WPNativeLInfinityProjection.inclusion
#print axioms Bolza.WPNativeLInfinityProjection.inclusion
#print Bolza.WPNativeLInfinityProjection.inclusion_ae
#print axioms Bolza.WPNativeLInfinityProjection.inclusion_ae
#print Bolza.WPNativeLInfinityProjection.inclusion_integral
#print axioms Bolza.WPNativeLInfinityProjection.inclusion_integral
#print Bolza.WPNativeLInfinityProjection.residual_integrable
#print axioms Bolza.WPNativeLInfinityProjection.residual_integrable
#print Bolza.WPNativeLInfinityProjection.residual_integral
#print axioms Bolza.WPNativeLInfinityProjection.residual_integral
#print Bolza.WPNativeLInfinityProjection.coefficientFamily
#print axioms Bolza.WPNativeLInfinityProjection.coefficientFamily
#print Bolza.WPNativeLInfinityProjection.actualField
#print axioms Bolza.WPNativeLInfinityProjection.actualField
#print Bolza.WPNativeLInfinityProjection.coefficientFamily_actual
#print axioms Bolza.WPNativeLInfinityProjection.coefficientFamily_actual
#print Bolza.WPNativeLInfinityProjection.actualField_antiI
#print axioms Bolza.WPNativeLInfinityProjection.actualField_antiI
#print Bolza.WPNativeLInfinityProjection.coefficientFamily_compatible
#print axioms Bolza.WPNativeLInfinityProjection.coefficientFamily_compatible
#print Bolza.WPNativeLInfinityProjection.coefficientFamily_measurable
#print axioms Bolza.WPNativeLInfinityProjection.coefficientFamily_measurable
#print Bolza.WPNativeLInfinityProjection.selected_recovery
#print axioms Bolza.WPNativeLInfinityProjection.selected_recovery
#print Bolza.WPNativeLInfinityProjection.selected_input
#print axioms Bolza.WPNativeLInfinityProjection.selected_input
#print Bolza.WPNativeLInfinityProjection.selected_scalar
#print axioms Bolza.WPNativeLInfinityProjection.selected_scalar
#print Bolza.WPNativeLInfinityProjection.selected_add
#print axioms Bolza.WPNativeLInfinityProjection.selected_add
#print Bolza.WPNativeLInfinityProjection.selected_norm
#print axioms Bolza.WPNativeLInfinityProjection.selected_norm
#print Bolza.WPNativeLInfinityProjection.ScalarHarmonic
#print axioms Bolza.WPNativeLInfinityProjection.ScalarHarmonic
#print Bolza.WPNativeLInfinityProjection.scalarField
#print axioms Bolza.WPNativeLInfinityProjection.scalarField
#print Bolza.WPNativeLInfinityProjection.output
#print axioms Bolza.WPNativeLInfinityProjection.output
#print Bolza.WPNativeLInfinityProjection.output_harmonic
#print axioms Bolza.WPNativeLInfinityProjection.output_harmonic
#print Bolza.WPNativeLInfinityProjection.output_scalarField
#print axioms Bolza.WPNativeLInfinityProjection.output_scalarField
#print Bolza.WPNativeLInfinityProjection.nativeInclusion
#print axioms Bolza.WPNativeLInfinityProjection.nativeInclusion
#print Bolza.WPNativeLInfinityProjection.nativeInclusion_ae
#print axioms Bolza.WPNativeLInfinityProjection.nativeInclusion_ae
#print Bolza.WPNativeLInfinityProjection.nativeInclusion_bound
#print axioms Bolza.WPNativeLInfinityProjection.nativeInclusion_bound
#print Bolza.WPNativeLInfinityProjection.nativeInclusion_integral
#print axioms Bolza.WPNativeLInfinityProjection.nativeInclusion_integral
#print Bolza.WPNativeLInfinityProjection.projection
#print axioms Bolza.WPNativeLInfinityProjection.projection
#print Bolza.WPNativeLInfinityProjection.projection_scalar
#print axioms Bolza.WPNativeLInfinityProjection.projection_scalar
#print Bolza.WPNativeLInfinityProjection.projection_harmonic
#print axioms Bolza.WPNativeLInfinityProjection.projection_harmonic
#print Bolza.WPNativeLInfinityProjection.projection_bound
#print axioms Bolza.WPNativeLInfinityProjection.projection_bound
#print Bolza.WPNativeLInfinityProjection.projection_Linfinity_bound
#print axioms Bolza.WPNativeLInfinityProjection.projection_Linfinity_bound
#print Bolza.WPNativeLInfinityProjection.output_native_norm
#print axioms Bolza.WPNativeLInfinityProjection.output_native_norm
#print Bolza.WPNativeLInfinityProjection.scalarField_L2_ae
#print axioms Bolza.WPNativeLInfinityProjection.scalarField_L2_ae
#print Bolza.WPNativeLInfinityProjection.scalarHarmonic_memLp
#print axioms Bolza.WPNativeLInfinityProjection.scalarHarmonic_memLp
#print Bolza.WPNativeLInfinityProjection.projection_identity
#print axioms Bolza.WPNativeLInfinityProjection.projection_identity
#print Bolza.WPNativeLInfinityProjection.projection_orthogonal
#print axioms Bolza.WPNativeLInfinityProjection.projection_orthogonal
