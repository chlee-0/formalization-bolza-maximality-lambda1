/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeLInfinityProjection
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeLInfinityRetraction
open Complex Metric Set Topology Filter Bundle MeasureTheory
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane ENNReal
open GluedCurve CurveAtlas LocalConformalFrame WPNativeBeltramiField
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

theorem norm_of_square_bound (z : ℂ) {m A : ℝ} (hm : 0<m) (hA : 0≤A)
    (h : ‖z‖^2*m≤A) : ‖z‖≤Real.sqrt (1/m)*Real.sqrt A := by
  have hh := Real.sqrt_le_sqrt ((le_div_iff₀ hm).mpr h)
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_div hA] at hh
  rw [Real.sqrt_div (by norm_num : (0:ℝ)≤1),Real.sqrt_one]
  simpa only [one_div,mul_comm,div_eq_mul_inv,one_mul] using hh

theorem infinity_norm_bound {X : Type*} [MeasurableSpace X] (vol : Measure X)
    (f : Lp ℂ ∞ vol) {B : ℝ} (hB : 0≤B) (hb : ∀ᵐ p ∂vol,‖f p‖≤B) : ‖f‖≤B := by
  have he := eLpNormEssSup_le_of_ae_bound hb
  rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)] at he
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top he
  simpa only [Lp.norm_def,ENNReal.toReal_ofReal hB] using ht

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

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem field_norm (F : K) : letI := HN;
    ‖F‖=LocalMaximalityWPNorm.wpNorm μ0 (OUT F) := by
  letI := HN
  rw [WPNativeLInfinityProjection.output_native_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F,
    LocalMaximalityWPNorm.wpNorm,LocalMaximalityWPNorm.native_wpNormSq g0 Γ0 h0 pr0 e0 ep0 sm0 hg0]

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem output_measurable (F : K) : Measurable (OUT F) :=
  BeltramiEnergy.selected_measurable C _ (WPNativeAmbientHilbert.nativeField C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F).measurable

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem output_pointwise_bound (F : K) (p : Space) : letI := HN;
    ‖OUT F p‖≤LocalMaximalityWPNorm.evaluationConstant sys*‖F‖ := by
  letI := HN
  have he := WPHarmonicBoundedness.automatic_evaluation C rho hr hpos g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys hm
    (coefficients F.val) (compatible F.val F.property.1) F.property.2 p
  rw [field_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F,LocalMaximalityWPNorm.evaluationConstant_eq]
  exact norm_of_square_bound (OUT F p) (LocalMaximalityWPNorm.evaluationMass_pos hsys0)
    (LocalMaximalityWPNorm.wpNormSq_nonneg μ0 (OUT F)) he

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem output_memLp (F : K) : MemLp (OUT F) ∞ μ0 := by
  letI := HN
  exact memLp_top_of_bound (output_measurable C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F).aestronglyMeasurable
    (LocalMaximalityWPNorm.evaluationConstant sys*‖F‖) (ae_of_all μ0 (output_pointwise_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F))

/-- The actual selected field defines an infinity class; no desired AE budget is supplied. -/
def toCoefficients (F : K) : Lp ℂ ∞ μ0 := (output_memLp C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F).toLp (OUT F)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem toCoefficients_ae (F : K) : (toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F : Space → ℂ)=ᵐ[μ0] OUT F :=
  MemLp.coeFn_toLp _
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem toCoefficients_bound (F : K) : letI := HN;
    ‖toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F‖≤LocalMaximalityWPNorm.evaluationConstant sys*‖F‖ := by
  letI := HN
  apply infinity_norm_bound μ0 _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg F))
  filter_upwards [toCoefficients_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F] with p hp
  rw [hp]
  exact output_pointwise_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F p

/-- Pointwise laws concern actual harmonic fields, not their canonical Lp representatives. -/
theorem output_add (F G : K) : OUT (F+G)=OUT F+OUT G := by
  change BeltramiEnergy.selected C (coefficients (F.val+G.val))=_
  rw [WPNativeBeltramiComplex.coefficients_add,WPHarmonicNorm.selected_add]
  rfl

theorem output_smul (a : ℂ) (F : K) : OUT (a • F)=a • OUT F := by
  have hh := congrArg (fun f : WPNativeBeltramiComplex.families rho => (f : WPHarmonicNorm.LocalFamily))
    ((WPNativeBeltramiComplex.coefficientsLinearEquiv rho).map_smul a F)
  change coefficients (a • F).val=a • coefficients F.val at hh
  change BeltramiEnergy.selected C (coefficients (a • F).val)=a • BeltramiEnergy.selected C (coefficients F.val)
  rw [hh,WPHarmonicNorm.selected_smul]

def fieldLinear : letI := HN;letI := HV;K →ₗ[ℂ] Lp ℂ ∞ μ0 := by
  letI := HN
  letI := HV
  exact {
    toFun := toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
    map_add' := by
      intro F G
      apply Lp.ext
      filter_upwards [toCoefficients_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (F+G),toCoefficients_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F,
        toCoefficients_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys G,Lp.coeFn_add (toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F) (toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys G)] with p hp hf hg ha
      change (toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (F+G)) p=(toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F+toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys G) p
      rw [hp,ha]
      change OUT (F+G) p=(toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F) p+(toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys G) p
      rw [output_add C rho,hf,hg]
      rfl
    map_smul' := by
      intro a F
      apply Lp.ext
      filter_upwards [toCoefficients_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (a • F),toCoefficients_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F,
        Lp.coeFn_smul a (toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)] with p hp hf ha
      change (toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (a • F)) p=(a • toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F) p
      rw [hp,ha]
      change OUT (a • F) p=a*(toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F) p
      rw [output_smul C rho]
      change a*OUT F p=a*(toCoefficients C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F) p
      rw [hf] }

def inclusion : letI := HN;letI := HV;K →L[ℂ] Lp ℂ ∞ μ0 := by
  letI := HN
  letI := HV
  exact (fieldLinear C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys).mkContinuous (LocalMaximalityWPNorm.evaluationConstant sys)
    (toCoefficients_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys)
local notation "JINF" => inclusion C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem inclusion_ae (F : K) : letI := HN;letI := HV;(JINF F : Space → ℂ)=ᵐ[μ0] OUT F := by
  letI := HN
  letI := HV
  exact toCoefficients_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem inclusion_bound (F : K) : letI := HN;letI := HV;
    ‖JINF F‖≤LocalMaximalityWPNorm.evaluationConstant sys*‖F‖ := by
  letI := HN
  letI := HV
  exact toCoefficients_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
/-- Entire harmonic field recovery uses only AE equality of the scalar class. -/
theorem projection_of_ae (η : Lp ℂ ∞ μ0) (F : K) (hη : (η : Space → ℂ)=ᵐ[μ0] OUT F) :
    letI := HN;letI := HV;PF η=F := by
  letI := HN
  letI := HV
  have he : NI η=HE F := by
    apply Lp.ext
    exact (WPNativeLInfinityProjection.nativeInclusion_ae g0 Γ0 h0 pr0 e0 ep0 sm0 hg0 η).trans
      (hη.trans (WPNativeHarmonicProjection.toNativeL2_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F).symm)
  rw [WPNativeLInfinityProjection.projection_scalar C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,he,WPNativeHarmonicProjection.projection_image C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem retraction (F : K) : letI := HN;letI := HV;PF (JINF F)=F := by
  letI := HN
  letI := HV
  exact projection_of_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (JINF F) F (inclusion_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem inclusion_injective : letI := HN;letI := HV;Function.Injective JINF := by
  letI := HN
  letI := HV
  intro F G h
  have he := congrArg (fun η => PF η) h
  simpa only [retraction C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys] using he

/-- A Banach coefficient projection; harmonicity remains the independent genuine predicate. -/
def coefficientProjection : letI := HN;letI := HV;Lp ℂ ∞ μ0 →L[ℂ] Lp ℂ ∞ μ0 := by
  letI := HN
  letI := HV
  exact (JINF).comp PF
local notation "QINF" => coefficientProjection C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem coefficientProjection_ae (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    (QINF η : Space → ℂ)=ᵐ[μ0] OUT (PF η) := by
  letI := HN
  letI := HV
  exact inclusion_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (PF η)
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem coefficientProjection_idempotent (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    QINF (QINF η)=QINF η := by
  letI := HN
  letI := HV
  change JINF (PF (JINF (PF η)))=JINF (PF η)
  rw [retraction C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys]
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem coefficientProjection_bound (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    ‖QINF η‖≤(LocalMaximalityWPNorm.evaluationConstant sys*Real.sqrt (μ0 Set.univ).toReal)*‖η‖ := by
  letI := HN
  letI := HV
  change ‖JINF (PF η)‖≤_
  have h := (inclusion_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys (PF η)).trans
    (mul_le_mul_of_nonneg_left (WPNativeLInfinityProjection.projection_Linfinity_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η)
      (Real.sqrt_nonneg _))
  simpa only [mul_assoc] using h
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem coefficientProjection_fixed_iff (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    QINF η=η ↔ ∃ F : K,(η : Space → ℂ)=ᵐ[μ0] OUT F := by
  letI := HN
  letI := HV
  constructor
  · intro h
    refine ⟨PF η,?_⟩
    have he := coefficientProjection_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η
    rw [h] at he
    exact he
  · rintro ⟨F,hF⟩
    change JINF (PF η)=η
    rw [projection_of_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys η F hF]
    apply Lp.ext
    exact (inclusion_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F).trans hF.symm
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys in
theorem projection_residual_zero (η : Lp ℂ ∞ μ0) : letI := HN;letI := HV;
    PF (η-QINF η)=0 := by
  letI := HN
  letI := HV
  change PF (η-JINF (PF η))=0
  rw [map_sub,retraction C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys,sub_self]
end Native
end Bolza.WPNativeLInfinityRetraction

run_cmd do
  for n in [
      ``Bolza.WPNativeLInfinityRetraction.norm_of_square_bound,
      ``Bolza.WPNativeLInfinityRetraction.infinity_norm_bound,
      ``Bolza.WPNativeLInfinityRetraction.field_norm,
      ``Bolza.WPNativeLInfinityRetraction.output_measurable,
      ``Bolza.WPNativeLInfinityRetraction.output_pointwise_bound,
      ``Bolza.WPNativeLInfinityRetraction.output_memLp,
      ``Bolza.WPNativeLInfinityRetraction.toCoefficients,
      ``Bolza.WPNativeLInfinityRetraction.toCoefficients_ae,
      ``Bolza.WPNativeLInfinityRetraction.toCoefficients_bound,
      ``Bolza.WPNativeLInfinityRetraction.output_add,
      ``Bolza.WPNativeLInfinityRetraction.output_smul,
      ``Bolza.WPNativeLInfinityRetraction.fieldLinear,
      ``Bolza.WPNativeLInfinityRetraction.inclusion,
      ``Bolza.WPNativeLInfinityRetraction.inclusion_ae,
      ``Bolza.WPNativeLInfinityRetraction.inclusion_bound,
      ``Bolza.WPNativeLInfinityRetraction.projection_of_ae,
      ``Bolza.WPNativeLInfinityRetraction.retraction,
      ``Bolza.WPNativeLInfinityRetraction.inclusion_injective,
      ``Bolza.WPNativeLInfinityRetraction.coefficientProjection,
      ``Bolza.WPNativeLInfinityRetraction.coefficientProjection_ae,
      ``Bolza.WPNativeLInfinityRetraction.coefficientProjection_idempotent,
      ``Bolza.WPNativeLInfinityRetraction.coefficientProjection_bound,
      ``Bolza.WPNativeLInfinityRetraction.coefficientProjection_fixed_iff,
      ``Bolza.WPNativeLInfinityRetraction.projection_residual_zero] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeLInfinityRetraction.norm_of_square_bound
#print axioms Bolza.WPNativeLInfinityRetraction.norm_of_square_bound
#print Bolza.WPNativeLInfinityRetraction.infinity_norm_bound
#print axioms Bolza.WPNativeLInfinityRetraction.infinity_norm_bound
#print Bolza.WPNativeLInfinityRetraction.field_norm
#print axioms Bolza.WPNativeLInfinityRetraction.field_norm
#print Bolza.WPNativeLInfinityRetraction.output_measurable
#print axioms Bolza.WPNativeLInfinityRetraction.output_measurable
#print Bolza.WPNativeLInfinityRetraction.output_pointwise_bound
#print axioms Bolza.WPNativeLInfinityRetraction.output_pointwise_bound
#print Bolza.WPNativeLInfinityRetraction.output_memLp
#print axioms Bolza.WPNativeLInfinityRetraction.output_memLp
#print Bolza.WPNativeLInfinityRetraction.toCoefficients
#print axioms Bolza.WPNativeLInfinityRetraction.toCoefficients
#print Bolza.WPNativeLInfinityRetraction.toCoefficients_ae
#print axioms Bolza.WPNativeLInfinityRetraction.toCoefficients_ae
#print Bolza.WPNativeLInfinityRetraction.toCoefficients_bound
#print axioms Bolza.WPNativeLInfinityRetraction.toCoefficients_bound
#print Bolza.WPNativeLInfinityRetraction.output_add
#print axioms Bolza.WPNativeLInfinityRetraction.output_add
#print Bolza.WPNativeLInfinityRetraction.output_smul
#print axioms Bolza.WPNativeLInfinityRetraction.output_smul
#print Bolza.WPNativeLInfinityRetraction.fieldLinear
#print axioms Bolza.WPNativeLInfinityRetraction.fieldLinear
#print Bolza.WPNativeLInfinityRetraction.inclusion
#print axioms Bolza.WPNativeLInfinityRetraction.inclusion
#print Bolza.WPNativeLInfinityRetraction.inclusion_ae
#print axioms Bolza.WPNativeLInfinityRetraction.inclusion_ae
#print Bolza.WPNativeLInfinityRetraction.inclusion_bound
#print axioms Bolza.WPNativeLInfinityRetraction.inclusion_bound
#print Bolza.WPNativeLInfinityRetraction.projection_of_ae
#print axioms Bolza.WPNativeLInfinityRetraction.projection_of_ae
#print Bolza.WPNativeLInfinityRetraction.retraction
#print axioms Bolza.WPNativeLInfinityRetraction.retraction
#print Bolza.WPNativeLInfinityRetraction.inclusion_injective
#print axioms Bolza.WPNativeLInfinityRetraction.inclusion_injective
#print Bolza.WPNativeLInfinityRetraction.coefficientProjection
#print axioms Bolza.WPNativeLInfinityRetraction.coefficientProjection
#print Bolza.WPNativeLInfinityRetraction.coefficientProjection_ae
#print axioms Bolza.WPNativeLInfinityRetraction.coefficientProjection_ae
#print Bolza.WPNativeLInfinityRetraction.coefficientProjection_idempotent
#print axioms Bolza.WPNativeLInfinityRetraction.coefficientProjection_idempotent
#print Bolza.WPNativeLInfinityRetraction.coefficientProjection_bound
#print axioms Bolza.WPNativeLInfinityRetraction.coefficientProjection_bound
#print Bolza.WPNativeLInfinityRetraction.coefficientProjection_fixed_iff
#print axioms Bolza.WPNativeLInfinityRetraction.coefficientProjection_fixed_iff
#print Bolza.WPNativeLInfinityRetraction.projection_residual_zero
#print axioms Bolza.WPNativeLInfinityRetraction.projection_residual_zero
