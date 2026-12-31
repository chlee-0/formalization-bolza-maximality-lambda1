/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeAmbientCoefficientAE
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.WPNativeHarmonicCoefficientQuotient
open Complex Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate ENNReal
open GluedCurve CurveAtlas LocalConformalFrame WPNativeCoverOrientation
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
attribute [local instance] WPNativeReflectedDeckAction.lowerTopology
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "V" => BoundedContinuousFunction ℍ ℂ
local notation "U" => Lp ℂ ∞ (volume : Measure ℍ)

section BoundedContinuous
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
variable (μ : Measure X)

def bcfInfinity (f : BoundedContinuousFunction X ℂ) : Lp ℂ ∞ μ :=
  (f.memLp_top (μ:=μ)).toLp f

theorem bcfInfinity_ae (f : BoundedContinuousFunction X ℂ) :
    (bcfInfinity μ f : X→ℂ)=ᵐ[μ] f := MemLp.coeFn_toLp _

theorem bcfInfinity_bound (f : BoundedContinuousFunction X ℂ) : ‖bcfInfinity μ f‖≤‖f‖ := by
  rw [bcfInfinity,Lp.norm_toLp]
  apply ENNReal.toReal_le_of_le_ofReal (norm_nonneg _)
  rw [eLpNorm_exponent_top (f.memLp_top (μ:=μ)).aestronglyMeasurable]
  exact eLpNormEssSup_le_of_ae_bound (ae_of_all μ f.norm_coe_le_norm)

def bcfInfinityLinear : BoundedContinuousFunction X ℂ →ₗ[ℂ] Lp ℂ ∞ μ where
  toFun := bcfInfinity μ
  map_add' f g := by
    apply Lp.ext
    filter_upwards [bcfInfinity_ae μ (f+g),Lp.coeFn_add (bcfInfinity μ f) (bcfInfinity μ g),
      bcfInfinity_ae μ f,bcfInfinity_ae μ g] with x ha hb hc hd
    change bcfInfinity μ (f+g) x=(bcfInfinity μ f+bcfInfinity μ g) x
    rw [ha,hb]
    change f x+g x=bcfInfinity μ f x+bcfInfinity μ g x
    rw [hc,hd]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [bcfInfinity_ae μ (a • f),Lp.coeFn_smul a (bcfInfinity μ f),
      bcfInfinity_ae μ f] with x ha hb hc
    change bcfInfinity μ (a • f) x=(a • bcfInfinity μ f) x
    rw [ha,hb]
    change a • f x=a • bcfInfinity μ f x
    rw [hc]

def bcfInfinityCLM : BoundedContinuousFunction X ℂ →L[ℂ] Lp ℂ ∞ μ :=
  (bcfInfinityLinear μ).mkContinuous 1 (fun f=>by
    change ‖bcfInfinity μ f‖≤1*‖f‖
    simpa only [one_mul] using bcfInfinity_bound μ f)

theorem bcfInfinityCLM_norm : ‖bcfInfinityCLM μ‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖bcfInfinity μ f‖≤1*‖f‖
  simpa only [one_mul] using bcfInfinity_bound μ f


end BoundedContinuous

/-- The actual independent reflected coefficient enters the SAME upper quotient. -/
def reflectedUpper (Γ0 : Subgroup (ℍ≃ᵢℍ)) :
    WPNativeReflectedBanach.reflectedSpace Γ0 →L[ℂ] U :=
  (bcfInfinityCLM (volume : Measure ℍ)).comp
    (WPNativeReflectedCoverCoefficient.coefficient Γ0)

theorem reflectedUpper_ae (Γ0 : Subgroup (ℍ≃ᵢℍ))
    (G : WPNativeReflectedBanach.reflectedSpace Γ0) :
    (reflectedUpper Γ0 G : ℍ→ℂ)=ᵐ[volume]
      (WPNativeReflectedCoverCoefficient.coefficient Γ0 G : ℍ→ℂ) :=
  bcfInfinity_ae _ _

theorem reflectedUpper_bound (Γ0 : Subgroup (ℍ≃ᵢℍ))
    (G : WPNativeReflectedBanach.reflectedSpace Γ0) : ‖reflectedUpper Γ0 G‖≤2*‖G‖ :=
  (bcfInfinity_bound _ _).trans (WPNativeReflectedCoverCoefficient.coefficient_bound Γ0 G)

theorem reflectedUpper_opNorm (Γ0 : Subgroup (ℍ≃ᵢℍ)) : ‖reflectedUpper Γ0‖≤2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (reflectedUpper_bound Γ0)

theorem reflectedUpper_ball (Γ0 : Subgroup (ℍ≃ᵢℍ))
    (G : WPNativeReflectedBanach.reflectedSpace Γ0) (hG : 2*‖G‖<1) :
    ‖reflectedUpper Γ0 G‖<1 := (reflectedUpper_bound Γ0 G).trans_lt hG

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
include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
def nativeUpper : letI := HN;letI := HV;K→L[ℂ] U := by
  letI := HN
  letI := HV
  exact (UP).comp JINF
local notation "NU" => nativeUpper C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativeUpper_ae (F : K) : letI := HN;letI := HV;
    (NU F : ℍ→ℂ)=ᵐ[volume] WPNativeHarmonicPullback.fieldCoefficient rho hr pr0 F := by
  letI := HN
  letI := HV
  have he := WPNativeAmbientCoefficientAE.toUpper_representation Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0
    (JINF F) (OUT F) (WPNativeLInfinityRetraction.inclusion_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F).symm
  change (NU F : ℍ→ℂ)=ᵐ[volume] WPNativeAmbientCoverCoefficient.scalarPullback pr0 C (OUT F) at he
  filter_upwards [he] with z hz
  rw [hz]
  unfold WPNativeAmbientCoverCoefficient.scalarPullback WPNativeLInfinityProjection.output
  rw [WPNativeAmbientL2.fromFunction_selected C F.val F.property.1]
  exact WPNativeAmbientCoverCoefficient.harmonic_recovery pr0 C rho hr hpos g0 hbase hg0
    sm0 zbase hpositive F z

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativeUpper_commutation (F : K) : letI := HN;letI := HV;
    NU F=bcfInfinityCLM (volume : Measure ℍ) (NJ F) := by
  letI := HN
  letI := HV
  apply Lp.ext
  filter_upwards [nativeUpper_ae C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F,bcfInfinity_ae (volume : Measure ℍ) (NJ F)]
    with z ha hb
  change NU F z=bcfInfinity (volume : Measure ℍ) (NJ F) z
  rw [ha,hb]
  exact (WPNativeReflectedCoverCoefficient.nativeCoefficient_recovery C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F z).symm

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativeUpper_reflected : letI := HN;letI := HV;
    NU=(reflectedUpper Γ0).comp J := by
  letI := HN
  letI := HV
  apply ContinuousLinearMap.ext
  intro F
  exact nativeUpper_commutation C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativeUpper_bound (F : K) : letI := HN;letI := HV;
    ‖NU F‖≤LocalMaximalityWPNorm.evaluationConstant sys*‖F‖ := by
  letI := HN
  letI := HV
  calc
    _≤‖JINF F‖ := WPNativeAmbientCoefficientAE.toUpper_bound Γ0 h0 pr0 e0 ep0 C sm0 rho hr hpos g0 hbase hg0 (JINF F)
    _≤_ := WPNativeLInfinityRetraction.inclusion_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativeUpper_ball (F : K) (hF : letI := HN;
    LocalMaximalityWPNorm.evaluationConstant sys*‖F‖<1) : letI := HN;letI := HV;
    ‖NU F‖<1 := by
  letI := HN
  letI := HV
  exact (nativeUpper_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F).trans_lt hF

end Native
end Bolza.WPNativeHarmonicCoefficientQuotient

run_cmd do
  for n in [
      ``Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinity,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinity_ae,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinity_bound,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinityLinear,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinityCLM,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinityCLM_norm,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper_ae,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper_bound,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper_opNorm,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper_ball,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper_ae,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper_commutation,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper_reflected,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper_bound,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper_ball] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinity
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinity_ae
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinity_bound
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinityLinear
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinityCLM
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinityCLM_norm
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper_ae
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper_bound
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper_opNorm
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper_ball
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper_ae
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper_commutation
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper_reflected
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper_bound
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper_ball
