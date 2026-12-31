/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeHarmonicCoefficientQuotient
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Bolza.WPNativeUpperPlanarLInfinity
open Complex Set Topology Filter MeasureTheory
open scoped UpperHalfPlane ENNReal NNReal
local notation "U" => Lp ℂ ∞ (volume : Measure ℍ)
local notation "Q" => Lp ℂ ∞ (volume : Measure ℂ)

def euclideanUpper : Measure ℍ := (volume : Measure ℂ).comap UpperHalfPlane.coe

def density (z : ℍ) : ℝ≥0∞ := ↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0) ^ 2)

theorem density_measurable : Measurable density := by
  have hi : Measurable (fun z : ℍ => (NNReal.mk z.im z.im_pos.le : ℝ≥0)) :=
    UpperHalfPlane.continuous_im.measurable.nnreal_mk
  exact ((measurable_const.div hi).pow_const 2).coe_nnreal_ennreal

theorem density_ne_zero (z : ℍ) : density z ≠ 0 := by
  have hi : (0 : ℝ≥0)<NNReal.mk z.im z.im_pos.le := z.im_pos
  have hd : 0<density z := by
    unfold density
    positivity
  exact ne_of_gt hd

theorem hyperbolic_ae_iff {p : ℍ→Prop} :
    (∀ᵐ z ∂(volume : Measure ℍ),p z) ↔ ∀ᵐ z ∂euclideanUpper,p z := by
  change (∀ᵐ z ∂euclideanUpper.withDensity density,p z) ↔ _
  rw [ae_withDensity_iff density_measurable]
  constructor
  · intro h
    filter_upwards [h] with z hz
    exact hz (density_ne_zero z)
  · intro h
    filter_upwards [h] with z hz
    exact fun _=>hz

theorem null_image (s : Set ℍ) (hs : (volume : Measure ℍ) s=0) :
    (volume : Measure ℂ) (UpperHalfPlane.coe '' s)=0 := by
  have he : euclideanUpper s=0 := by
    have h : ∀ᵐ z ∂(volume : Measure ℍ),z∉s := by simpa only [ae_iff,not_not,ofPred_mem_eq] using hs
    have h' := hyperbolic_ae_iff.mp h
    simpa only [ae_iff,not_not,ofPred_mem_eq] using h'
  rw [← UpperHalfPlane.measurableEmbedding_coe.comap_apply]
  exact he

theorem ae_from_upper {p : ℂ→Prop}
    (hu : ∀ᵐ (w : ℍ) ∂(volume : Measure ℍ),p (w:ℂ))
    (hout : ∀ z,z∉range UpperHalfPlane.coe→p z) : ∀ᵐ z ∂(volume : Measure ℂ),p z := by
  apply ae_iff.mpr
  have hn := null_image {w : ℍ | ¬p (w:ℂ)} (ae_iff.mp hu)
  apply measure_mono_null _ hn
  intro z hz
  by_cases he : z∈range UpperHalfPlane.coe
  · rcases he with ⟨w,rfl⟩
    exact ⟨w,hz,rfl⟩
  · exact False.elim (hz (hout z he))

def zeroExtend (f : ℍ→ℂ) : ℂ→ℂ := Function.extend UpperHalfPlane.coe f (fun _=>0)

theorem zeroExtend_coe (f : ℍ→ℂ) (w : ℍ) : zeroExtend f (w:ℂ)=f w :=
  UpperHalfPlane.coe_injective.extend_apply _ _ _

theorem zeroExtend_off (f : ℍ→ℂ) (z : ℂ) (hz : z∉range UpperHalfPlane.coe) :
    zeroExtend f z=0 := Function.extend_apply' _ _ _ hz

theorem zeroExtend_add (f g : ℍ→ℂ) : zeroExtend (f+g)=zeroExtend f+zeroExtend g := by
  funext z
  by_cases hz : z∈range UpperHalfPlane.coe
  · rcases hz with ⟨w,rfl⟩
    simp only [zeroExtend_coe,Pi.add_apply]
  · simp only [Pi.add_apply,zeroExtend_off _ z hz,add_zero]

theorem zeroExtend_smul (a : ℂ) (f : ℍ→ℂ) : zeroExtend (a • f)=a • zeroExtend f := by
  funext z
  by_cases hz : z∈range UpperHalfPlane.coe
  · rcases hz with ⟨w,rfl⟩
    simp only [zeroExtend_coe,Pi.smul_apply]
  · simp only [Pi.smul_apply,zeroExtend_off _ z hz,smul_zero]

theorem zeroExtend_measurable (f : ℍ→ℂ) (hf : Measurable f) : Measurable (zeroExtend f) :=
  UpperHalfPlane.measurableEmbedding_coe.measurable_extend hf measurable_const

theorem zeroExtend_ae_congr (f g : ℍ→ℂ) (h : f=ᵐ[(volume : Measure ℍ)]g) :
    zeroExtend f=ᵐ[(volume : Measure ℂ)]zeroExtend g := by
  apply ae_from_upper
  · simpa only [Filter.EventuallyEq,zeroExtend_coe] using h
  · intro z hz
    rw [zeroExtend_off f z hz,zeroExtend_off g z hz]

theorem zeroExtend_aestronglyMeasurable (f : ℍ→ℂ)
    (hf : AEStronglyMeasurable f (volume : Measure ℍ)) :
    AEStronglyMeasurable (zeroExtend f) (volume : Measure ℂ) := by
  have hm : AEStronglyMeasurable (zeroExtend (hf.mk f)) (volume : Measure ℂ) :=
    (zeroExtend_measurable (hf.mk f) hf.measurable_mk).aestronglyMeasurable
  exact hm.congr (zeroExtend_ae_congr (hf.mk f) f hf.ae_eq_mk.symm)

theorem zeroExtend_ae_bound (f : ℍ→ℂ) (b : ℝ) (hb : 0≤b)
    (hf : ∀ᵐ w ∂(volume : Measure ℍ),‖f w‖≤b) :
    ∀ᵐ z ∂(volume : Measure ℂ),‖zeroExtend f z‖≤b := by
  apply ae_from_upper
  · simpa only [Filter.EventuallyEq,zeroExtend_coe] using hf
  · intro z hz
    rw [zeroExtend_off f z hz,norm_zero]
    exact hb

theorem zeroExtend_memLp (f : U) : MemLp (zeroExtend f) ∞ (volume : Measure ℂ) :=
  memLp_top_of_bound (zeroExtend_aestronglyMeasurable f (Lp.aestronglyMeasurable f)) ‖f‖
    (zeroExtend_ae_bound f ‖f‖ (norm_nonneg _) (WPNativeLInfinityProjection.input_bound (volume : Measure ℍ) f))

def toPlane (f : U) : Q := (zeroExtend_memLp f).toLp (zeroExtend f)

theorem toPlane_ae (f : U) : (toPlane f : ℂ→ℂ)=ᵐ[volume]zeroExtend f :=
  MemLp.coeFn_toLp _

theorem toPlane_representation (f : U) (r : ℍ→ℂ) (hr : r=ᵐ[volume]f) :
    (toPlane f : ℂ→ℂ)=ᵐ[volume]zeroExtend r :=
  (toPlane_ae f).trans (zeroExtend_ae_congr r f hr).symm

theorem toPlane_bound (f : U) : ‖toPlane f‖≤‖f‖ := by
  rw [toPlane,Lp.norm_toLp]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
  rw [eLpNorm_exponent_top (zeroExtend_aestronglyMeasurable f (Lp.aestronglyMeasurable f))]
  exact eLpNormEssSup_le_of_ae_bound (zeroExtend_ae_bound f ‖f‖ (norm_nonneg _) (WPNativeLInfinityProjection.input_bound (volume : Measure ℍ) f))

def toPlaneLinear : U →ₗ[ℂ] Q where
  toFun := toPlane
  map_add' f g := by
    apply Lp.ext
    filter_upwards [toPlane_ae (f+g),Lp.coeFn_add (toPlane f) (toPlane g),
      toPlane_ae f,toPlane_ae g,zeroExtend_ae_congr ((f+g : U) : ℍ→ℂ)
        ((f : ℍ→ℂ)+(g : ℍ→ℂ)) (Lp.coeFn_add f g)] with z ha hb hc hd he
    change toPlane (f+g) z=(toPlane f+toPlane g) z
    rw [ha,he,zeroExtend_add,hb]
    simp only [Pi.add_apply,hc,hd]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [toPlane_ae (a • f),Lp.coeFn_smul a (toPlane f),toPlane_ae f,
      zeroExtend_ae_congr ((a • f : U) : ℍ→ℂ) (a • (f : ℍ→ℂ)) (Lp.coeFn_smul a f)]
      with z ha hb hc hd
    change toPlane (a • f) z=(a • toPlane f) z
    rw [ha,hd,zeroExtend_smul,hb]
    simp only [Pi.smul_apply,hc]

def toPlaneCLM : U →L[ℂ] Q :=
  toPlaneLinear.mkContinuous 1 (fun f=>by
    change ‖toPlane f‖≤1*‖f‖
    simpa only [one_mul] using toPlane_bound f)

theorem toPlaneCLM_norm : ‖toPlaneCLM‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖toPlane f‖≤1*‖f‖
  simpa only [one_mul] using toPlane_bound f

theorem toPlaneCLM_ball (f : U) (hf : ‖f‖<1) : ‖toPlaneCLM f‖<1 :=
  (toPlane_bound f).trans_lt hf

open Bundle
open scoped Manifold ContDiff ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame WPNativeCoverOrientation
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
attribute [local instance] WPNativeReflectedDeckAction.lowerTopology
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

/-- The SAME independently defined reflected input enters the actual plane quotient. -/
def reflectedPlane (Γ0 : Subgroup (ℍ≃ᵢℍ)) :
    WPNativeReflectedBanach.reflectedSpace Γ0 →L[ℂ] Q :=
  toPlaneCLM.comp (WPNativeHarmonicCoefficientQuotient.reflectedUpper Γ0)

theorem reflectedPlane_ae (Γ0 : Subgroup (ℍ≃ᵢℍ))
    (G : WPNativeReflectedBanach.reflectedSpace Γ0) :
    (reflectedPlane Γ0 G : ℂ→ℂ)=ᵐ[volume]
      zeroExtend (WPNativeReflectedCoverCoefficient.coefficient Γ0 G : ℍ→ℂ) :=
  toPlane_representation _ _ (WPNativeHarmonicCoefficientQuotient.reflectedUpper_ae Γ0 G).symm

theorem reflectedPlane_bound (Γ0 : Subgroup (ℍ≃ᵢℍ))
    (G : WPNativeReflectedBanach.reflectedSpace Γ0) : ‖reflectedPlane Γ0 G‖≤2*‖G‖ :=
  (toPlane_bound _).trans (WPNativeHarmonicCoefficientQuotient.reflectedUpper_bound Γ0 G)

theorem reflectedPlane_opNorm (Γ0 : Subgroup (ℍ≃ᵢℍ)) : ‖reflectedPlane Γ0‖≤2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (reflectedPlane_bound Γ0)

theorem reflectedPlane_ball (Γ0 : Subgroup (ℍ≃ᵢℍ))
    (G : WPNativeReflectedBanach.reflectedSpace Γ0) (hG : 2*‖G‖<1) :
    ‖reflectedPlane Γ0 G‖<1 := (reflectedPlane_bound Γ0 G).trans_lt hG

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
local notation "HN" => WPNativeBeltramiComplex.nativeNormedGroup C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
variable (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)
local notation "HV" => WPNativeBeltramiComplex.nativeNormedSpace C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "K" => WPNativeBeltramiComplex.fields rho
local notation "WP" F => LocalMaximalityWPNorm.wpNorm μ0 (WPNativeLInfinityProjection.output C rho F)



local notation "J" => WPNativeReflectedBanach.inclusion C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive


local notation "JINF" => WPNativeLInfinityRetraction.inclusion C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
local notation "UP" => WPNativeAmbientCoefficientAE.toUpperCLM Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0
local notation "NJ" => WPNativeReflectedCoverCoefficient.nativeCoefficient C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive
local notation "OUT" => WPNativeLInfinityProjection.output C rho
local notation "NU" => WPNativeHarmonicCoefficientQuotient.nativeUpper C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
def nativePlane : letI := HN;letI := HV;K→L[ℂ] Q := by
  letI := HN
  letI := HV
  exact toPlaneCLM.comp (NU)
local notation "NP" => nativePlane C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativePlane_ae (F : K) : letI := HN;letI := HV;
    (NP F : ℂ→ℂ)=ᵐ[volume]
      zeroExtend (WPNativeHarmonicPullback.fieldCoefficient rho hr pr0 F) := by
  letI := HN
  letI := HV
  exact toPlane_representation _ _
    (WPNativeHarmonicCoefficientQuotient.nativeUpper_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F).symm

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativePlane_commutation (F : K) : letI := HN;letI := HV;
    NP F=toPlaneCLM (WPNativeHarmonicCoefficientQuotient.bcfInfinityCLM
      (volume : Measure ℍ) (NJ F)) := by
  letI := HN
  letI := HV
  exact congrArg toPlaneCLM
    (WPNativeHarmonicCoefficientQuotient.nativeUpper_commutation C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativePlane_reflected : letI := HN;letI := HV;
    NP=(reflectedPlane Γ0).comp J := by
  letI := HN
  letI := HV
  have he := congrArg (fun T : K→L[ℂ] U=>toPlaneCLM.comp T)
    (WPNativeHarmonicCoefficientQuotient.nativeUpper_reflected C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive)
  exact he

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativePlane_bound (F : K) : letI := HN;letI := HV;
    ‖NP F‖≤LocalMaximalityWPNorm.evaluationConstant sys*‖F‖ := by
  letI := HN
  letI := HV
  exact (toPlane_bound (NU F)).trans
    (WPNativeHarmonicCoefficientQuotient.nativeUpper_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativePlane_ball (F : K) (hF : letI := HN;
    LocalMaximalityWPNorm.evaluationConstant sys*‖F‖<1) : letI := HN;letI := HV;
    ‖NP F‖<1 := by
  letI := HN
  letI := HV
  exact (nativePlane_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F).trans_lt hF

end Native
end Bolza.WPNativeUpperPlanarLInfinity

run_cmd do
  for n in [
      ``Bolza.WPNativeUpperPlanarLInfinity.euclideanUpper,
      ``Bolza.WPNativeUpperPlanarLInfinity.density,
      ``Bolza.WPNativeUpperPlanarLInfinity.density_measurable,
      ``Bolza.WPNativeUpperPlanarLInfinity.density_ne_zero,
      ``Bolza.WPNativeUpperPlanarLInfinity.hyperbolic_ae_iff,
      ``Bolza.WPNativeUpperPlanarLInfinity.null_image,
      ``Bolza.WPNativeUpperPlanarLInfinity.ae_from_upper,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_coe,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_off,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_add,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_smul,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_measurable,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_ae_congr,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_aestronglyMeasurable,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_ae_bound,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_memLp,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlane,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlane_ae,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlane_representation,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlane_bound,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlaneLinear,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlaneCLM,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlaneCLM_norm,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlaneCLM_ball,
      ``Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane,
      ``Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane_ae,
      ``Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane_bound,
      ``Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane_opNorm,
      ``Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane_ball,
      ``Bolza.WPNativeUpperPlanarLInfinity.nativePlane,
      ``Bolza.WPNativeUpperPlanarLInfinity.nativePlane_ae,
      ``Bolza.WPNativeUpperPlanarLInfinity.nativePlane_commutation,
      ``Bolza.WPNativeUpperPlanarLInfinity.nativePlane_reflected,
      ``Bolza.WPNativeUpperPlanarLInfinity.nativePlane_bound,
      ``Bolza.WPNativeUpperPlanarLInfinity.nativePlane_ball] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.WPNativeUpperPlanarLInfinity.euclideanUpper
#print axioms Bolza.WPNativeUpperPlanarLInfinity.density
#print axioms Bolza.WPNativeUpperPlanarLInfinity.density_measurable
#print axioms Bolza.WPNativeUpperPlanarLInfinity.density_ne_zero
#print axioms Bolza.WPNativeUpperPlanarLInfinity.hyperbolic_ae_iff
#print axioms Bolza.WPNativeUpperPlanarLInfinity.null_image
#print axioms Bolza.WPNativeUpperPlanarLInfinity.ae_from_upper
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_coe
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_off
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_add
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_smul
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_measurable
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_ae_congr
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_aestronglyMeasurable
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_ae_bound
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend_memLp
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlane
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlane_ae
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlane_representation
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlane_bound
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlaneLinear
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlaneCLM
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlaneCLM_norm
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlaneCLM_ball
#print axioms Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane
#print axioms Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane_ae
#print axioms Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane_bound
#print axioms Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane_opNorm
#print axioms Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane_ball
#print axioms Bolza.WPNativeUpperPlanarLInfinity.nativePlane
#print axioms Bolza.WPNativeUpperPlanarLInfinity.nativePlane_ae
#print axioms Bolza.WPNativeUpperPlanarLInfinity.nativePlane_commutation
#print axioms Bolza.WPNativeUpperPlanarLInfinity.nativePlane_reflected
#print axioms Bolza.WPNativeUpperPlanarLInfinity.nativePlane_bound
#print axioms Bolza.WPNativeUpperPlanarLInfinity.nativePlane_ball
