/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeUpperPlanarLInfinity
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Bolza.WPNativePlanarBeltramiRepresentatives
open Complex Set Filter MeasureTheory
open scoped UpperHalfPlane ENNReal
local notation "U" => Lp ℂ ∞ (volume : Measure ℍ)
local notation "Q" => Lp ℂ ∞ (volume : Measure ℂ)
local notation "V" => BoundedContinuousFunction ℍ ℂ
open WPNativeUpperPlanarLInfinity
section ArbitraryMeasure
variable {α : Type*} [MeasurableSpace α] (μ : Measure α)
def measurableVersion (f : Lp ℂ ∞ μ) : α → ℂ := (Lp.aestronglyMeasurable f).mk f
theorem version_measurable (f : Lp ℂ ∞ μ) : Measurable (measurableVersion μ f) :=
  (Lp.aestronglyMeasurable f).measurable_mk
theorem version_ae (f : Lp ℂ ∞ μ) : measurableVersion μ f =ᵐ[μ] f :=
  (Lp.aestronglyMeasurable f).ae_eq_mk.symm
def boundedVersion (f : Lp ℂ ∞ μ) (x : α) : ℂ :=
  if ‖measurableVersion μ f x‖ ≤ ‖f‖ then measurableVersion μ f x else 0
theorem bounded_measurable (f : Lp ℂ ∞ μ) : Measurable (boundedVersion μ f) :=
  (version_measurable μ f).ite
    (measurableSet_le (version_measurable μ f).norm measurable_const) measurable_const
theorem bounded_bound (f : Lp ℂ ∞ μ) (x : α) : ‖boundedVersion μ f x‖ ≤ ‖f‖ := by
  unfold boundedVersion
  split_ifs with h
  · exact h
  · simpa only [norm_zero] using norm_nonneg f
theorem bounded_ae (f : Lp ℂ ∞ μ) : boundedVersion μ f =ᵐ[μ] f := by
  filter_upwards [version_ae μ f, WPNativeLInfinityProjection.input_bound μ f] with x hx hb
  unfold boundedVersion
  rw [hx, if_pos hb]
theorem bounded_zero (f : Lp ℂ ∞ μ) (hf : ‖f‖ = 0) : boundedVersion μ f = 0 := by
  funext x
  exact norm_eq_zero.mp (le_antisymm (by simpa only [hf] using bounded_bound μ f x) (norm_nonneg _))
theorem bounded_memLp (f : Lp ℂ ∞ μ) : MemLp (boundedVersion μ f) ∞ μ :=
  memLp_top_of_bound (bounded_measurable μ f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall (bounded_bound μ f))
theorem bounded_quotient (f : Lp ℂ ∞ μ) : (bounded_memLp μ f).toLp (boundedVersion μ f) = f := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (bounded_ae μ f)
theorem bounded_strict (f : Lp ℂ ∞ μ) (hf : ‖f‖ < 1) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ ∀ x, ‖boundedVersion μ f x‖ ≤ k :=
  ⟨‖f‖, norm_nonneg _, hf, bounded_bound μ f⟩

end ArbitraryMeasure

theorem zeroExtend_point_bound (f : ℍ → ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hf : ∀ w, ‖f w‖ ≤ b) (z : ℂ) : ‖zeroExtend f z‖ ≤ b := by
  by_cases hz : z ∈ range UpperHalfPlane.coe
  · rcases hz with ⟨w, rfl⟩
    rw [zeroExtend_coe]
    exact hf w
  · rw [zeroExtend_off _ z hz, norm_zero]
    exact hb

def planeRepresentative (f : U) : ℂ → ℂ := zeroExtend (boundedVersion (volume : Measure ℍ) f)

theorem plane_measurable (f : U) : Measurable (planeRepresentative f) :=
  zeroExtend_measurable _ (bounded_measurable _ f)

theorem plane_coe (f : U) (z : ℍ) :
    planeRepresentative f (z:ℂ) = boundedVersion (volume : Measure ℍ) f z :=
  zeroExtend_coe _ z

theorem plane_off (f : U) (z : ℂ) (hz : z ∉ range UpperHalfPlane.coe) :
    planeRepresentative f z = 0 := zeroExtend_off _ z hz

theorem plane_bound (f : U) (z : ℂ) : ‖planeRepresentative f z‖ ≤ ‖f‖ :=
  zeroExtend_point_bound _ _ (norm_nonneg _) (bounded_bound _ f) z

theorem plane_zero (f : U) (hf : ‖f‖ = 0) : planeRepresentative f = 0 := by
  funext z
  exact norm_eq_zero.mp (le_antisymm (by simpa only [hf] using plane_bound f z) (norm_nonneg _))

theorem plane_ae (f : U) : (toPlaneCLM f : ℂ → ℂ) =ᵐ[volume] planeRepresentative f :=
  toPlane_representation f _ (bounded_ae _ f)

theorem plane_memLp (f : U) : MemLp (planeRepresentative f) ∞ (volume : Measure ℂ) :=
  memLp_top_of_bound (plane_measurable f).aestronglyMeasurable ‖f‖ (ae_of_all _ (plane_bound f))

theorem plane_quotient (f : U) :
    (plane_memLp f).toLp (planeRepresentative f) = toPlaneCLM f := by
  apply Lp.ext
  exact (MemLp.coeFn_toLp _).trans (plane_ae f).symm

theorem plane_uniform (f : U) (hf : ‖f‖ < 1) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ Measurable (planeRepresentative f) ∧
      (∀ z, ‖planeRepresentative f z‖ ≤ k) ∧
      (∀ z, z ∉ range UpperHalfPlane.coe → planeRepresentative f z = 0) :=
  ⟨‖f‖, norm_nonneg _, hf, plane_measurable f, plane_bound f, plane_off f⟩

/-- Preserve the SAME continuous preferred upper function at EVERY upper point. -/
def preferredPlane (F : V) : ℂ → ℂ := zeroExtend F

theorem preferred_measurable (F : V) : Measurable (preferredPlane F) :=
  zeroExtend_measurable _ F.continuous.measurable

theorem preferred_coe (F : V) (z : ℍ) : preferredPlane F (z:ℂ) = F z := zeroExtend_coe _ z

theorem preferred_off (F : V) (z : ℂ) (hz : z ∉ range UpperHalfPlane.coe) :
    preferredPlane F z = 0 := zeroExtend_off _ z hz

theorem preferred_bound (F : V) (b : ℝ) (hb : ‖F‖ ≤ b) (z : ℂ) :
    ‖preferredPlane F z‖ ≤ b :=
  zeroExtend_point_bound _ _ ((norm_nonneg _).trans hb)
    (fun w => (F.norm_coe_le_norm w).trans hb) z

theorem preferred_ae (F : V) :
    (toPlaneCLM (WPNativeHarmonicCoefficientQuotient.bcfInfinityCLM
      (volume : Measure ℍ) F) : ℂ → ℂ) =ᵐ[volume] preferredPlane F :=
  toPlane_representation _ _ (WPNativeHarmonicCoefficientQuotient.bcfInfinity_ae
    (volume : Measure ℍ) F).symm

theorem reflected_preferred_ae (Γ0 : Subgroup (ℍ ≃ᵢ ℍ))
    (G : WPNativeReflectedBanach.reflectedSpace Γ0) :
    (reflectedPlane Γ0 G : ℂ → ℂ) =ᵐ[volume]
      preferredPlane (WPNativeReflectedCoverCoefficient.coefficient Γ0 G) :=
  reflectedPlane_ae Γ0 G

theorem reflected_preferred_bound (Γ0 : Subgroup (ℍ ≃ᵢ ℍ))
    (G : WPNativeReflectedBanach.reflectedSpace Γ0) (z : ℂ) :
    ‖preferredPlane (WPNativeReflectedCoverCoefficient.coefficient Γ0 G) z‖ ≤ 2 * ‖G‖ :=
  preferred_bound _ _ (WPNativeReflectedCoverCoefficient.coefficient_bound Γ0 G) z

theorem reflected_preferred_uniform (Γ0 : Subgroup (ℍ ≃ᵢ ℍ))
    (G : WPNativeReflectedBanach.reflectedSpace Γ0) (hG : 2 * ‖G‖ < 1) :
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧
      Measurable (preferredPlane (WPNativeReflectedCoverCoefficient.coefficient Γ0 G)) ∧
      ∀ z, ‖preferredPlane (WPNativeReflectedCoverCoefficient.coefficient Γ0 G) z‖ ≤ k :=
  ⟨2 * ‖G‖, mul_nonneg (by norm_num) (norm_nonneg _), hG,
    preferred_measurable _, reflected_preferred_bound Γ0 G⟩
open Bundle
open scoped Manifold ContDiff ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame WPNativeCoverOrientation
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
attribute [local instance] WPNativeReflectedDeckAction.lowerTopology
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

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
theorem native_preferred_ae (F : K) : letI := HN; letI := HV;
    (WPNativeUpperPlanarLInfinity.nativePlane C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F : ℂ → ℂ) =ᵐ[volume]
      preferredPlane (NJ F) := by
  letI := HN
  letI := HV
  rw [nativePlane_commutation C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F]
  exact preferred_ae (NJ F)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem native_preferred_bound (F : K) (z : ℂ) : letI := HN; letI := HV;
    ‖preferredPlane (NJ F) z‖ ≤ LocalMaximalityWPNorm.evaluationConstant sys * ‖F‖ := by
  letI := HN
  letI := HV
  exact preferred_bound _ _ (WPNativeReflectedCoverCoefficient.nativeCoefficient_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F) z

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem native_preferred_covariance (F : K) (g : Γ0) (z : ℍ) :
    letI := HN; letI := HV;
    preferredPlane (NJ F) ((g : ℍ ≃ᵢ ℍ) z : ℂ) *
      conj (WPNativeQuadraticPullback.deckDerivative (g : ℍ ≃ᵢ ℍ) z) /
      WPNativeQuadraticPullback.deckDerivative (g : ℍ ≃ᵢ ℍ) z =
      preferredPlane (NJ F) (z : ℂ) := by
  letI := HN
  letI := HV
  rw [preferred_coe, preferred_coe]
  exact WPNativeReflectedCoverCoefficient.coefficient_covariance pr0 sm0 C rho hr hpos
    g0 hbase hg0 zbase hpositive Γ0 e0 ep0 (J F) g z

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem native_preferred_uniform (F : K)
    (hF : letI := HN; LocalMaximalityWPNorm.evaluationConstant sys * ‖F‖ < 1) :
    letI := HN; letI := HV;
    ∃ k : ℝ, 0 ≤ k ∧ k < 1 ∧ Measurable (preferredPlane (NJ F)) ∧
      ∀ z, ‖preferredPlane (NJ F) z‖ ≤ k := by
  letI := HN
  letI := HV
  have hb := WPNativeReflectedCoverCoefficient.nativeCoefficient_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F
  exact ⟨LocalMaximalityWPNorm.evaluationConstant sys * ‖F‖,
    (norm_nonneg _).trans hb, hF, preferred_measurable _, native_preferred_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F⟩
end Native
end Bolza.WPNativePlanarBeltramiRepresentatives

run_cmd do
  for n in [
      ``Bolza.WPNativePlanarBeltramiRepresentatives.measurableVersion,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.version_measurable,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.version_ae,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.boundedVersion,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.bounded_measurable,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.bounded_bound,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.bounded_ae,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.bounded_zero,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.bounded_memLp,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.bounded_quotient,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.bounded_strict,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.zeroExtend_point_bound,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.planeRepresentative,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.plane_measurable,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.plane_coe,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.plane_off,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.plane_bound,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.plane_zero,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.plane_ae,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.plane_memLp,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.plane_quotient,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.plane_uniform,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.preferredPlane,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.preferred_measurable,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.preferred_coe,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.preferred_off,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.preferred_bound,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.preferred_ae,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.reflected_preferred_ae,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.reflected_preferred_bound,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.reflected_preferred_uniform,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.native_preferred_ae,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.native_preferred_bound,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.native_preferred_covariance,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.native_preferred_uniform] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.measurableVersion
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.version_measurable
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.version_ae
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.boundedVersion
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.bounded_measurable
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.bounded_bound
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.bounded_ae
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.bounded_zero
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.bounded_memLp
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.bounded_quotient
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.bounded_strict
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.zeroExtend_point_bound
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.planeRepresentative
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.plane_measurable
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.plane_coe
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.plane_off
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.plane_bound
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.plane_zero
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.plane_ae
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.plane_memLp
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.plane_quotient
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.plane_uniform
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.preferredPlane
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.preferred_measurable
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.preferred_coe
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.preferred_off
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.preferred_bound
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.preferred_ae
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.reflected_preferred_ae
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.reflected_preferred_bound
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.reflected_preferred_uniform
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.native_preferred_ae
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.native_preferred_bound
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.native_preferred_covariance
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.native_preferred_uniform
