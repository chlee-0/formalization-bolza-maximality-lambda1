/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeReflectedEmbedding
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Bolza.WPNativeReflectedCoverCoefficient
open Complex Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate ENNReal
open GluedCurve CurveAtlas LocalConformalFrame H0ComplexRegularBundle
open WPNativeReflectedHarmonic WPNativeReflectedDeckAction WPNativeCoverOrientation WPNativeReflectedBanach
open WPNativeHarmonicPullback WPNativeComplexDeckAction WPNativeQuadraticPullback
attribute [local instance] lowerTopology
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "V" => BoundedContinuousFunction ℍ ℂ

theorem mirrorLower_continuous : Continuous mirrorLower :=
  (Complex.continuous_conj.comp UpperHalfPlane.continuous_coe).subtype_mk _
def mirrorContinuous : C(ℍ,Lower) := ⟨mirrorLower,mirrorLower_continuous⟩

def coefficient (Γ0 : Subgroup (ℍ≃ᵢℍ)) : reflectedSpace Γ0→L[ℂ] V :=
  (-2:ℂ) • ((BoundedContinuousFunction.compContinuousCLM ℂ ℂ mirrorContinuous).comp
    (reflectedSpace Γ0).subtypeL)
theorem coefficient_apply (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : reflectedSpace Γ0) (z : ℍ) :
    coefficient Γ0 G z=-2*G.val (mirrorLower z) := rfl

theorem coefficient_bound (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : reflectedSpace Γ0) :
    ‖coefficient Γ0 G‖≤2*‖G‖ := by
  have h := BoundedContinuousFunction.norm_compContinuous_le G.val mirrorContinuous
  calc
    _=2*‖G.val.compContinuous mirrorContinuous‖ := by
      change ‖(-2:ℂ) • G.val.compContinuous mirrorContinuous‖=_
      rw [norm_smul]
      norm_num
    _≤2*‖G.val‖ := mul_le_mul_of_nonneg_left h (by norm_num)
    _=2*‖G‖ := rfl
theorem coefficient_opNorm (Γ0 : Subgroup (ℍ≃ᵢℍ)) : ‖coefficient Γ0‖≤2 :=
  (coefficient Γ0).opNorm_le_bound (by norm_num) (coefficient_bound Γ0)

theorem coefficient_normalization (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : reflectedSpace Γ0) (z : ℍ) :
    coefficient Γ0 G z=-2*recoverLinear G.val (conj (z:ℂ))/((1/z.im^2:ℝ):ℂ) := by
  rw [coefficient_apply]
  change _=-2*recoverLinear G.val (mirrorLower z).val/_
  rw [recover_at]
  have hy : (z.im:ℂ)≠0 := by exact_mod_cast ne_of_gt z.im_pos
  simp only [mirrorLower,Complex.conj_im,neg_sq,UpperHalfPlane.im]
  push_cast
  field_simp [hy]

/-- Total expression; holomorphy is proved only on the genuine upper domain. -/
def upperQuadratic (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : reflectedSpace Γ0) (z : ℂ) : ℂ :=
  -2*conj (recoverLinear G.val (conj z))
theorem upperQuadratic_add (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G H : reflectedSpace Γ0) (z : ℂ) :
    upperQuadratic Γ0 (G+H) z=upperQuadratic Γ0 G z+upperQuadratic Γ0 H z := by
  change -2*conj (recoverLinear (G.val+H.val) (conj z))=_
  rw [map_add]
  simp only [Pi.add_apply,map_add,upperQuadratic]
  ring
theorem upperQuadratic_smul (Γ0 : Subgroup (ℍ≃ᵢℍ)) (c : ℂ) (G : reflectedSpace Γ0) (z : ℂ) :
    upperQuadratic Γ0 (c • G) z=conj c*upperQuadratic Γ0 G z := by
  change -2*conj (recoverLinear (c • G.val) (conj z))=_
  rw [map_smul]
  simp only [Pi.smul_apply,smul_eq_mul,map_mul,RingHom.id_apply,upperQuadratic]
  ring

theorem upperQuadratic_holomorphic (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : reflectedSpace Γ0) :
    DifferentiableOn ℂ (upperQuadratic Γ0 G) {z : ℂ | 0<z.im} := by
  have hG := ((mem_reflectedSpace Γ0 G.val).mp G.property).1
  intro z hz
  have hz' : (conj z).im<0 := by simpa using neg_neg_of_pos (show 0<z.im from hz)
  have hd := (hG.differentiableAt ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz')).conj_conj
  have hd' : DifferentiableAt ℂ (fun z=>conj (recoverLinear G.val (conj z))) z := by
    convert! hd using 1 <;> simp only [starRingEnd_self_apply]
  exact (hd'.const_mul (-2:ℂ)).differentiableWithinAt

theorem upperQuadratic_analytic (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : reflectedSpace Γ0) :
    AnalyticOnNhd ℂ (upperQuadratic Γ0 G) {z : ℂ | 0<z.im} :=
  (upperQuadratic_holomorphic Γ0 G).analyticOnNhd
    (isOpen_lt continuous_const Complex.continuous_im)
theorem coefficient_quadratic (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : reflectedSpace Γ0) (z : ℍ) :
    coefficient Γ0 G z=conj (upperQuadratic Γ0 G (z:ℂ))*((z.im^2:ℝ):ℂ) := by
  rw [coefficient_normalization]
  simp only [upperQuadratic,map_mul,map_neg,map_ofNat,starRingEnd_self_apply]
  push_cast
  field_simp

theorem mirror_deck_at_upper (g : ℍ≃ᵢℍ) (z : ℍ) :
    deckEquiv g (mirrorLower z)=mirrorLower (g z) := by
  apply mirrorUpper_injective
  rw [mirror_deck,upper_lower,upper_lower]
theorem mirror_derivative_at_upper (g : ℍ≃ᵢℍ) (z : ℍ) :
    mirrorDerivative g (mirrorLower z)=conj (deckDerivative g z) := by
  simp only [mirrorDerivative,upper_lower]
theorem scalar_quadratic_covariance (q t a : ℂ) (h : t*(conj a)^2=q) :
    (-2*conj t)*a^2=-2*conj q := by
  have hh := congrArg conj h
  simp only [map_mul,map_pow,starRingEnd_self_apply] at hh
  calc
    _=-2*(conj t*a^2) := by ring
    _=_ := by rw [hh]
theorem upperQuadratic_covariance (Γ0 : Subgroup (ℍ≃ᵢℍ)) (G : reflectedSpace Γ0)
    (g : Γ0) (z : ℍ) :
    upperQuadratic Γ0 G ((g : ℍ≃ᵢℍ) z:ℂ)*(deckDerivative (g : ℍ≃ᵢℍ) z)^2=
      upperQuadratic Γ0 G (z:ℂ) := by
  have h := ((mem_reflectedSpace Γ0 G.val).mp G.property).2 g (mirrorLower z)
  rw [mirror_deck_at_upper,mirror_derivative_at_upper] at h
  exact scalar_quadratic_covariance _ _ _ h

section Native
variable (pr0 : ℍ→Space)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)
  (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
  (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
  (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
  (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
    (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z w))
  (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)
  (Γ0 : Subgroup (ℍ≃ᵢℍ)) (e0 : ThinPartEmbeddedCollar.Ambient Γ0≃ₜSpace)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)
include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem coefficient_covariance (G : reflectedSpace Γ0) (g : Γ0) (z : ℍ) :
    coefficient Γ0 G ((g : ℍ≃ᵢℍ) z)*conj (deckDerivative (g : ℍ≃ᵢℍ) z)/
      deckDerivative (g : ℍ≃ᵢℍ) z=coefficient Γ0 G z := by
  rw [coefficient_quadratic,coefficient_quadratic]
  simpa only [Complex.ofReal_pow] using normalized_covariance _ _ _ _ _
    (ne_of_gt z.im_pos) (ne_of_gt ((g : ℍ≃ᵢℍ) z).im_pos)
    (WPNativeQuadraticPullback.actual_deck_derivative_ne_zero pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g z)
    (upperQuadratic_covariance Γ0 G g z)
    (actual_deck_density pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive Γ0 e0 ep0 g z)
end Native

section NativeBound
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

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
def nativeCoefficient : letI := HN;letI := HV;K→L[ℂ] V := by
  letI := HN
  letI := HV
  exact (coefficient Γ0).comp J
local notation "NJ" => nativeCoefficient C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativeCoefficient_apply (F : K) (z : ℍ) : letI := HN;letI := HV;
    NJ F z=coefficient Γ0 (J F) z := rfl

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativeCoefficient_recovery (F : K) (z : ℍ) : letI := HN;letI := HV;
    NJ F z=fieldCoefficient rho hr pr0 F z := by
  letI := HN
  letI := HV
  rw [nativeCoefficient_apply,coefficient_normalization]
  change -2*recoverLinear (J F).val (mirrorLower z).val/((1/z.im^2:ℝ):ℂ)=_
  rw [inclusion_recover C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F (mirrorLower z)]
  exact reflected_recovery_at pr0 rho hr F z

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativeCoefficient_bound (F : K) : letI := HN;letI := HV;
    ‖NJ F‖≤LocalMaximalityWPNorm.evaluationConstant sys*‖F‖ := by
  letI := HN
  letI := HV
  calc
    _≤2*‖J F‖ := coefficient_bound Γ0 (J F)
    _≤2*(((1/2:ℝ)*LocalMaximalityWPNorm.evaluationConstant sys)*‖F‖) :=
      mul_le_mul_of_nonneg_left
        (inclusion_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F) (by norm_num)
    _=_ := by ring

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem nativeCoefficient_pointnorm (F : K) (z : ℍ) : letI := HN;letI := HV;
    ‖NJ F z‖=‖WPNativeLInfinityProjection.output C rho F (pr0 z)‖ := by
  letI := HN
  letI := HV
  rw [nativeCoefficient_recovery,
    fieldCoefficient_norm pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive F z]
end NativeBound
end Bolza.WPNativeReflectedCoverCoefficient

run_cmd do
  for n in [
      ``Bolza.WPNativeReflectedCoverCoefficient.mirrorLower_continuous,
      ``Bolza.WPNativeReflectedCoverCoefficient.mirrorContinuous,
      ``Bolza.WPNativeReflectedCoverCoefficient.coefficient,
      ``Bolza.WPNativeReflectedCoverCoefficient.coefficient_apply,
      ``Bolza.WPNativeReflectedCoverCoefficient.coefficient_bound,
      ``Bolza.WPNativeReflectedCoverCoefficient.coefficient_opNorm,
      ``Bolza.WPNativeReflectedCoverCoefficient.coefficient_normalization,
      ``Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic,
      ``Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_add,
      ``Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_smul,
      ``Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_holomorphic,
      ``Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_analytic,
      ``Bolza.WPNativeReflectedCoverCoefficient.coefficient_quadratic,
      ``Bolza.WPNativeReflectedCoverCoefficient.mirror_deck_at_upper,
      ``Bolza.WPNativeReflectedCoverCoefficient.mirror_derivative_at_upper,
      ``Bolza.WPNativeReflectedCoverCoefficient.scalar_quadratic_covariance,
      ``Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_covariance,
      ``Bolza.WPNativeReflectedCoverCoefficient.coefficient_covariance,
      ``Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient,
      ``Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_apply,
      ``Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_recovery,
      ``Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_bound,
      ``Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_pointnorm] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeReflectedCoverCoefficient.mirrorLower_continuous
#print axioms Bolza.WPNativeReflectedCoverCoefficient.mirrorLower_continuous
#print Bolza.WPNativeReflectedCoverCoefficient.mirrorContinuous
#print axioms Bolza.WPNativeReflectedCoverCoefficient.mirrorContinuous
#print Bolza.WPNativeReflectedCoverCoefficient.coefficient
#print axioms Bolza.WPNativeReflectedCoverCoefficient.coefficient
#print Bolza.WPNativeReflectedCoverCoefficient.coefficient_apply
#print axioms Bolza.WPNativeReflectedCoverCoefficient.coefficient_apply
#print Bolza.WPNativeReflectedCoverCoefficient.coefficient_bound
#print axioms Bolza.WPNativeReflectedCoverCoefficient.coefficient_bound
#print Bolza.WPNativeReflectedCoverCoefficient.coefficient_opNorm
#print axioms Bolza.WPNativeReflectedCoverCoefficient.coefficient_opNorm
#print Bolza.WPNativeReflectedCoverCoefficient.coefficient_normalization
#print axioms Bolza.WPNativeReflectedCoverCoefficient.coefficient_normalization
#print Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic
#print axioms Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic
#print Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_add
#print axioms Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_add
#print Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_smul
#print axioms Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_smul
#print Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_holomorphic
#print axioms Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_holomorphic
#print Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_analytic
#print axioms Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_analytic
#print Bolza.WPNativeReflectedCoverCoefficient.coefficient_quadratic
#print axioms Bolza.WPNativeReflectedCoverCoefficient.coefficient_quadratic
#print Bolza.WPNativeReflectedCoverCoefficient.mirror_deck_at_upper
#print axioms Bolza.WPNativeReflectedCoverCoefficient.mirror_deck_at_upper
#print Bolza.WPNativeReflectedCoverCoefficient.mirror_derivative_at_upper
#print axioms Bolza.WPNativeReflectedCoverCoefficient.mirror_derivative_at_upper
#print Bolza.WPNativeReflectedCoverCoefficient.scalar_quadratic_covariance
#print axioms Bolza.WPNativeReflectedCoverCoefficient.scalar_quadratic_covariance
#print Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_covariance
#print axioms Bolza.WPNativeReflectedCoverCoefficient.upperQuadratic_covariance
#print Bolza.WPNativeReflectedCoverCoefficient.coefficient_covariance
#print axioms Bolza.WPNativeReflectedCoverCoefficient.coefficient_covariance
#print Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient
#print axioms Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient
#print Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_apply
#print axioms Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_apply
#print Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_recovery
#print axioms Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_recovery
#print Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_bound
#print axioms Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_bound
#print Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_pointnorm
#print axioms Bolza.WPNativeReflectedCoverCoefficient.nativeCoefficient_pointnorm
