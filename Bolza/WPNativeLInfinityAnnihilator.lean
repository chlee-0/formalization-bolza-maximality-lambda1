/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeLInfinityRetraction
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeLInfinityAnnihilator
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas LocalConformalFrame WPNativeBeltramiField
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

variable {K E : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
theorem zero_iff_tests (e : K →ₗᵢ[ℂ] E) (x : E) (y : K)
    (hr : ∀ z : K,inner ℂ (e z) (x-e y)=0) :
    (∀ z : K,inner ℂ (e z) x=0) ↔ y=0 := by
  constructor
  · intro hx
    have ho := hr y
    rw [inner_sub_right,hx y,zero_sub,neg_eq_zero] at ho
    have hz : e y=0 := inner_self_eq_zero.mp ho
    apply e.injective
    simpa only [map_zero] using hz
  · intro hy z
    have ho := hr z
    simpa only [hy,map_zero,sub_zero] using ho
variable {X : Type*} [MeasurableSpace X] (vol : Measure X)
theorem pairing_integrable (x z : Lp ℂ 2 vol) (f h : X → ℂ)
    (hx : (x : X → ℂ)=ᵐ[vol] f) (hz : (z : X → ℂ)=ᵐ[vol] h) :
    Integrable (fun p => f p*conj (h p)) vol := by
  apply (L2.integrable_inner z x).congr
  filter_upwards [hx,hz] with p hp hq
  simp only [RCLike.inner_apply',hp,hq,mul_comm]
theorem pairing_eq_inner (x z : Lp ℂ 2 vol) (f h : X → ℂ)
    (hx : (x : X → ℂ)=ᵐ[vol] f) (hz : (z : X → ℂ)=ᵐ[vol] h) :
    (∫ p,f p*conj (h p) ∂vol)=inner ℂ z x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx,hz] with p hp hq
  simp only [RCLike.inner_apply',hp,hq,mul_comm]

section Independent
variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (vol : Measure Space)
/-- Tests actual independent harmonic fields, without mentioning a projection. -/
def pairing (η : Lp ℂ ∞ vol) (F : WPNativeBeltramiComplex.fields rho) : ℂ :=
  ∫ p,η p*conj (WPNativeLInfinityProjection.output C rho F p) ∂vol
/-- Native analytic annihilation, not physical Teichmuller triviality. -/
def Annihilates (η : Lp ℂ ∞ vol) : Prop :=
  ∀ F : WPNativeBeltramiComplex.fields rho,pairing C rho vol η F=0
end Independent
section Regular
variable (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
/-- The actual independent harmonic field of an actual regular quadratic tensor. -/
def regularField (s : H0ComplexRegularBundle.RegularTensorSection) : WPNativeBeltramiComplex.fields rho :=
  (WPNativeBeltramiComplex.coefficientsAddEquiv rho).symm
    ⟨WPDiskHarmonicPullback.localBeltrami s rho,
      WPDiskHarmonicPullback.localBeltrami_compatible s rho hr hpos,
      WPHarmonicTensorAdmission.normalized_harmonic rho s hpos⟩
theorem regularField_coefficients (s : H0ComplexRegularBundle.RegularTensorSection) :
    coefficients (regularField rho hr hpos s).val=WPDiskHarmonicPullback.localBeltrami s rho := by
  exact congrArg (fun f : WPNativeBeltramiComplex.families rho => (f : WPHarmonicNorm.LocalFamily))
    ((WPNativeBeltramiComplex.coefficientsAddEquiv rho).apply_symm_apply _)
theorem regularField_surjective : Function.Surjective (regularField rho hr hpos) := by
  intro F
  let s := WPHarmonicTensorAdmission.regularTensor (coefficients F.val) rho hr
    (compatible F.val F.property.1) F.property.2
  refine ⟨s,?_⟩
  apply (WPNativeBeltramiComplex.coefficientsAddEquiv rho).injective
  apply Subtype.ext
  change coefficients (regularField rho hr hpos s).val=coefficients F.val
  rw [regularField_coefficients]
  exact WPHarmonicTensorAdmission.local_recovery_family (coefficients F.val) rho hr
    (compatible F.val F.property.1) F.property.2 hpos
end Regular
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

local notation "AN" => Annihilates C rho μ0
local notation "PAIR" => pairing C rho μ0
local notation "QINF" => WPNativeLInfinityRetraction.coefficientProjection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_pairing_integrable (η : Lp ℂ ∞ μ0) (F : K) :
    Integrable (fun p => η p*conj (OUT F p)) μ0 := by
  exact pairing_integrable μ0 (NI η) (HT F) η (OUT F)
    (WPNativeLInfinityProjection.nativeInclusion_ae g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 η)
    (WPNativeHarmonicProjection.toNativeL2_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_pairing_inner (η : Lp ℂ ∞ μ0) (F : K) : letI := HN;letI := HV;
    PAIR η F=inner ℂ (HE F) (NI η) := by
  letI := HN
  letI := HV
  exact pairing_eq_inner μ0 (NI η) (HT F) η (OUT F)
    (WPNativeLInfinityProjection.nativeInclusion_ae g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 η)
    (WPNativeHarmonicProjection.toNativeL2_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem native_residual_inner (η : Lp ℂ ∞ μ0) (F : K) : letI := HN;letI := HV;
    inner ℂ (HE F) (NI η-HE (PF η))=0 := by
  letI := HN
  letI := HV
  have h := WPNativeHarmonicProjection.projection_residual C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (NI η)
  rw [← WPNativeLInfinityProjection.projection_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys] at h
  have hz := ((HE).toLinearMap.range.mem_orthogonal' _).mp h (HE F) ⟨F,rfl⟩
  exact inner_eq_zero_symm.mp hz
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem annihilator_iff_projection_zero (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    AN η ↔ PF η=0 := by
  letI := HN
  letI := HV
  have hz := zero_iff_tests HE (NI η) (PF η) (native_residual_inner C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η)
  change (∀ F : K,PAIR η F=0) ↔ PF η=0
  simp_rw [native_pairing_inner C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  exact hz
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem annihilator_iff_regular_tests (η : Lp ℂ ∞ μ0) :
    AN η ↔ ∀ s : H0ComplexRegularBundle.RegularTensorSection,
      PAIR η (regularField rho hr hpos s)=0 := by
  constructor
  · intro h s
    exact h _
  · intro h F
    obtain ⟨s,hs⟩ := regularField_surjective rho hr hpos F
    rw [← hs]
    exact h s
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem residual_annihilates (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    AN (η-QINF η) := by
  letI := HN
  letI := HV
  exact (annihilator_iff_projection_zero C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (η-QINF η)).mpr
    (WPNativeLInfinityRetraction.projection_residual_zero C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem annihilator_iff_coefficient_zero (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    AN η ↔ QINF η=0 := by
  letI := HN
  letI := HV
  rw [annihilator_iff_projection_zero C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
  change PF η=0 ↔ (WPNativeLInfinityRetraction.inclusion C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys) (PF η)=0
  constructor
  · intro h
    rw [h,map_zero]
  · intro h
    apply WPNativeLInfinityRetraction.inclusion_injective C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
    simpa only [map_zero] using h
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_eq_iff_difference_annihilates (η ξ : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    PF η=PF ξ ↔ AN (η-ξ) := by
  letI := HN
  letI := HV
  rw [annihilator_iff_projection_zero C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,map_sub,sub_eq_zero]
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem annihilator_inclusion_iff_zero (F : K) : letI := HN;letI := HV;
    AN ((WPNativeLInfinityRetraction.inclusion C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys) F) ↔ F=0 := by
  letI := HN
  letI := HV
  rw [annihilator_iff_projection_zero C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,WPNativeLInfinityRetraction.retraction C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
end Native
end Bolza.WPNativeLInfinityAnnihilator

run_cmd do
  for n in [
      ``Bolza.WPNativeLInfinityAnnihilator.zero_iff_tests,
      ``Bolza.WPNativeLInfinityAnnihilator.pairing_integrable,
      ``Bolza.WPNativeLInfinityAnnihilator.pairing_eq_inner,
      ``Bolza.WPNativeLInfinityAnnihilator.pairing,
      ``Bolza.WPNativeLInfinityAnnihilator.Annihilates,
      ``Bolza.WPNativeLInfinityAnnihilator.regularField,
      ``Bolza.WPNativeLInfinityAnnihilator.regularField_coefficients,
      ``Bolza.WPNativeLInfinityAnnihilator.regularField_surjective,
      ``Bolza.WPNativeLInfinityAnnihilator.native_pairing_integrable,
      ``Bolza.WPNativeLInfinityAnnihilator.native_pairing_inner,
      ``Bolza.WPNativeLInfinityAnnihilator.native_residual_inner,
      ``Bolza.WPNativeLInfinityAnnihilator.annihilator_iff_projection_zero,
      ``Bolza.WPNativeLInfinityAnnihilator.annihilator_iff_regular_tests,
      ``Bolza.WPNativeLInfinityAnnihilator.residual_annihilates,
      ``Bolza.WPNativeLInfinityAnnihilator.annihilator_iff_coefficient_zero,
      ``Bolza.WPNativeLInfinityAnnihilator.projection_eq_iff_difference_annihilates,
      ``Bolza.WPNativeLInfinityAnnihilator.annihilator_inclusion_iff_zero] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeLInfinityAnnihilator.zero_iff_tests
#print axioms Bolza.WPNativeLInfinityAnnihilator.zero_iff_tests
#print Bolza.WPNativeLInfinityAnnihilator.pairing_integrable
#print axioms Bolza.WPNativeLInfinityAnnihilator.pairing_integrable
#print Bolza.WPNativeLInfinityAnnihilator.pairing_eq_inner
#print axioms Bolza.WPNativeLInfinityAnnihilator.pairing_eq_inner
#print Bolza.WPNativeLInfinityAnnihilator.pairing
#print axioms Bolza.WPNativeLInfinityAnnihilator.pairing
#print Bolza.WPNativeLInfinityAnnihilator.Annihilates
#print axioms Bolza.WPNativeLInfinityAnnihilator.Annihilates
#print Bolza.WPNativeLInfinityAnnihilator.regularField
#print axioms Bolza.WPNativeLInfinityAnnihilator.regularField
#print Bolza.WPNativeLInfinityAnnihilator.regularField_coefficients
#print axioms Bolza.WPNativeLInfinityAnnihilator.regularField_coefficients
#print Bolza.WPNativeLInfinityAnnihilator.regularField_surjective
#print axioms Bolza.WPNativeLInfinityAnnihilator.regularField_surjective
#print Bolza.WPNativeLInfinityAnnihilator.native_pairing_integrable
#print axioms Bolza.WPNativeLInfinityAnnihilator.native_pairing_integrable
#print Bolza.WPNativeLInfinityAnnihilator.native_pairing_inner
#print axioms Bolza.WPNativeLInfinityAnnihilator.native_pairing_inner
#print Bolza.WPNativeLInfinityAnnihilator.native_residual_inner
#print axioms Bolza.WPNativeLInfinityAnnihilator.native_residual_inner
#print Bolza.WPNativeLInfinityAnnihilator.annihilator_iff_projection_zero
#print axioms Bolza.WPNativeLInfinityAnnihilator.annihilator_iff_projection_zero
#print Bolza.WPNativeLInfinityAnnihilator.annihilator_iff_regular_tests
#print axioms Bolza.WPNativeLInfinityAnnihilator.annihilator_iff_regular_tests
#print Bolza.WPNativeLInfinityAnnihilator.residual_annihilates
#print axioms Bolza.WPNativeLInfinityAnnihilator.residual_annihilates
#print Bolza.WPNativeLInfinityAnnihilator.annihilator_iff_coefficient_zero
#print axioms Bolza.WPNativeLInfinityAnnihilator.annihilator_iff_coefficient_zero
#print Bolza.WPNativeLInfinityAnnihilator.projection_eq_iff_difference_annihilates
#print axioms Bolza.WPNativeLInfinityAnnihilator.projection_eq_iff_difference_annihilates
#print Bolza.WPNativeLInfinityAnnihilator.annihilator_inclusion_iff_zero
#print axioms Bolza.WPNativeLInfinityAnnihilator.annihilator_inclusion_iff_zero
