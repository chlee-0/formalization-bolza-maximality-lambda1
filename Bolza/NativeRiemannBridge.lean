/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.WPNativePlanarBeltramiRepresentatives
import Bolza.RiemannBridge

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 200000
set_option diagnostics true
set_option Elab.async false
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency true
namespace Bolza.NativeRiemannBridge
open Complex Set Filter MeasureTheory
open scoped UpperHalfPlane ENNReal ComplexConjugate
open WPNativePlanarBeltramiRepresentatives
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
/-- Apply verified normalized MRMT to the SAME native preferred coefficient. -/
theorem native_exists_unique_normalized (F : K)
    (hF : letI := HN;LocalMaximalityWPNorm.evaluationConstant sys * ‖F‖ < 1) :
    letI := HN;letI := HV;
    ∃! f : ℂ → ℂ,
    (RiemannDynamics.OrientationPreservingHomeo f ∧ RiemannDynamics.MemW12loc f ∧
      ∀ᵐ z ∂(volume : Measure ℂ),RiemannDynamics.dzbar f z =
        preferredPlane (NJ F) z * RiemannDynamics.dz f z) ∧ f 0 = 0 ∧ f 1 = 1 := by
  letI := HN
  letI := HV
  obtain ⟨k,hk0,hk1,hmβ,hb⟩ := native_preferred_uniform C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F hF
  exact Bolza.RiemannBridge.exists_unique_normalized (preferredPlane (NJ F)) hmβ k hk1 hb

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
/-- A chosen normalized planar solution; no parameter regularity is asserted. -/
def nativeSolution (F : K)
    (hF : letI := HN;LocalMaximalityWPNorm.evaluationConstant sys * ‖F‖ < 1) :
    letI := HN;letI := HV;ℂ → ℂ := by
  letI := HN
  letI := HV
  exact Classical.choose (native_exists_unique_normalized C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F hF).exists

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativeSolution_spec (F : K)
    (hF : letI := HN;LocalMaximalityWPNorm.evaluationConstant sys * ‖F‖ < 1) :
    letI := HN;letI := HV;
    let f := nativeSolution C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F hF
    (RiemannDynamics.OrientationPreservingHomeo f ∧ RiemannDynamics.MemW12loc f ∧
      ∀ᵐ z ∂(volume : Measure ℂ),RiemannDynamics.dzbar f z =
        preferredPlane (NJ F) z * RiemannDynamics.dz f z) ∧ f 0 = 0 ∧ f 1 = 1 := by
  letI := HN
  letI := HV
  exact Classical.choose_spec (native_exists_unique_normalized C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F hF).exists

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
/-- Only an a.e. representative changes; global normalization keeps SAME solution. -/
theorem nativeSolution_eq_of_ae (F F' : K)
    (hF : letI := HN;LocalMaximalityWPNorm.evaluationConstant sys * ‖F‖ < 1)
    (hF' : letI := HN;LocalMaximalityWPNorm.evaluationConstant sys * ‖F'‖ < 1)
    (hAE : letI := HN;letI := HV;
      preferredPlane (NJ F) =ᵐ[(volume : Measure ℂ)] preferredPlane (NJ F')) :
    letI := HN;letI := HV;
    nativeSolution C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F hF = nativeSolution C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F' hF' := by
  letI := HN
  letI := HV
  obtain ⟨k,hk0,hk1,hmβ,hb⟩ := native_preferred_uniform C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F hF
  exact Bolza.RiemannBridge.normalized_eq_of_ae _ _ hmβ k hk1 hb hAE _ _
    (nativeSolution_spec C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F hF) (nativeSolution_spec C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F' hF')

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
/-- The zero native field has the literal zero preferred planar coefficient. -/
theorem native_zero_coefficient : letI := HN;letI := HV;
    preferredPlane (NJ (0 : K)) = 0 := by
  letI := HN
  letI := HV
  funext z
  have hz : ‖preferredPlane (NJ (0 : K)) z‖ ≤ 0 := by
    simpa only [norm_zero,mul_zero] using native_preferred_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive (0 : K) z
  exact norm_eq_zero.mp (le_antisymm hz (norm_nonneg _))

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
/-- A genuine zero-coefficient instance, without identifying a surface family. -/
theorem native_zero_exists_unique_normalized : letI := HN;letI := HV;
    ∃! f : ℂ → ℂ,
      (RiemannDynamics.OrientationPreservingHomeo f ∧ RiemannDynamics.MemW12loc f ∧
        ∀ᵐ z ∂(volume : Measure ℂ),RiemannDynamics.dzbar f z = 0) ∧ f 0 = 0 ∧ f 1 = 1 := by
  letI := HN
  letI := HV
  have hsmall : LocalMaximalityWPNorm.evaluationConstant sys * ‖(0 : K)‖ < 1 := by simp
  have h := native_exists_unique_normalized C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive (0 : K) hsmall
  simpa only [native_zero_coefficient C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive,Pi.zero_apply,zero_mul] using h

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
/-- Every supplied nonzero native coefficient direction has a small nonzero
admissible multiple. No existence of a nonzero physical direction is assumed away. -/
theorem native_exists_small_nonzero (F : K)
    (hFpoint : letI := HN;letI := HV;∃ z : ℍ,(NJ F) z ≠ 0) :
    letI := HN;letI := HV;
    ∃ a : ℝ,0 < a ∧ preferredPlane (NJ ((a : ℂ) • F)) ≠ 0 ∧
      LocalMaximalityWPNorm.evaluationConstant sys * ‖((a : ℂ) • F)‖ < 1 ∧
      ∃! f : ℂ → ℂ,
        (RiemannDynamics.OrientationPreservingHomeo f ∧ RiemannDynamics.MemW12loc f ∧
          ∀ᵐ z ∂(volume : Measure ℂ),RiemannDynamics.dzbar f z =
            preferredPlane (NJ ((a : ℂ) • F)) z * RiemannDynamics.dz f z) ∧
          f 0 = 0 ∧ f 1 = 1 := by
  letI := HN
  letI := HV
  let L := LocalMaximalityWPNorm.evaluationConstant sys
  let a : ℝ := 1 / (|L| * ‖F‖ + 1)
  have hd : 0 < |L| * ‖F‖ + 1 := by positivity
  have ha : 0 < a := one_div_pos.mpr hd
  have heq : a * (|L| * ‖F‖ + 1) = 1 := div_mul_cancel₀ 1 (ne_of_gt hd)
  have hn : ‖((a : ℂ) • F)‖ = a * ‖F‖ := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ha]
  have hb : L * ‖((a : ℂ) • F)‖ ≤ a * (|L| * ‖F‖) := by
    rw [hn]
    calc
      L * (a * ‖F‖) ≤ |L| * (a * ‖F‖) :=
        mul_le_mul_of_nonneg_right (le_abs_self L) (mul_nonneg ha.le (norm_nonneg _))
      _ = a * (|L| * ‖F‖) := by ring
  have hsmall : L * ‖((a : ℂ) • F)‖ < 1 := by nlinarith [heq,ha]
  have hβ : preferredPlane (NJ ((a : ℂ) • F)) ≠ 0 := by
    obtain ⟨z,hz⟩ := hFpoint
    intro hzero
    have he := congrFun hzero (z : ℂ)
    rw [preferred_coe,map_smul] at he
    change (a : ℂ) * (NJ F) z = 0 at he
    exact (mul_ne_zero (by exact_mod_cast (ne_of_gt ha)) hz) he
  exact ⟨a,ha,hβ,hsmall,native_exists_unique_normalized C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive ((a : ℂ) • F) hsmall⟩

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
/-- ONE ball gives planar coefficient admissibility in every native direction.
This is not a marked chart or a common radius for spectral strict decrease. -/
theorem native_uniform_ball : letI := HN;letI := HV;
    ∃ δ : ℝ,0 < δ ∧ ∀ F : K,‖F‖ < δ →
      ∃! f : ℂ → ℂ,
        (RiemannDynamics.OrientationPreservingHomeo f ∧ RiemannDynamics.MemW12loc f ∧
          ∀ᵐ z ∂(volume : Measure ℂ),RiemannDynamics.dzbar f z =
            preferredPlane (NJ F) z * RiemannDynamics.dz f z) ∧ f 0 = 0 ∧ f 1 = 1 := by
  letI := HN
  letI := HV
  let L := LocalMaximalityWPNorm.evaluationConstant sys
  let δ : ℝ := 1 / (|L| + 1)
  have hd : 0 < |L| + 1 := by positivity
  have hδ : 0 < δ := one_div_pos.mpr hd
  have heq : δ * (|L| + 1) = 1 := div_mul_cancel₀ 1 (ne_of_gt hd)
  refine ⟨δ,hδ,?_⟩
  intro F hF
  have h₁ := mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg F)
  have h₂ := mul_le_mul_of_nonneg_left hF.le (abs_nonneg L)
  have hsmall : L * ‖F‖ < 1 := by nlinarith [heq,hδ]
  exact native_exists_unique_normalized C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F hsmall
end Native
end Bolza.NativeRiemannBridge
run_cmd do
  for n in [``Bolza.NativeRiemannBridge.native_exists_unique_normalized,
      ``Bolza.NativeRiemannBridge.nativeSolution,
      ``Bolza.NativeRiemannBridge.nativeSolution_spec,
      ``Bolza.NativeRiemannBridge.nativeSolution_eq_of_ae,
      ``Bolza.NativeRiemannBridge.native_zero_coefficient,
      ``Bolza.NativeRiemannBridge.native_zero_exists_unique_normalized,
      ``Bolza.NativeRiemannBridge.native_exists_small_nonzero,
      ``Bolza.NativeRiemannBridge.native_uniform_ball] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some v := i.value? then
      if v.hasSorry then Lean.throwError m!"{n}: recovery in body"
#print axioms Bolza.NativeRiemannBridge.native_exists_unique_normalized
#print axioms Bolza.NativeRiemannBridge.nativeSolution
#print axioms Bolza.NativeRiemannBridge.nativeSolution_spec
#print axioms Bolza.NativeRiemannBridge.nativeSolution_eq_of_ae
#print axioms Bolza.NativeRiemannBridge.native_zero_coefficient
#print axioms Bolza.NativeRiemannBridge.native_zero_exists_unique_normalized
#print axioms Bolza.NativeRiemannBridge.native_exists_small_nonzero
#print axioms Bolza.NativeRiemannBridge.native_uniform_ball
