/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeHarmonicPullback
public import Mathlib.Analysis.Calculus.Deriv.Star
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Bolza.WPNativeReflectedHarmonic
open Complex Set Topology Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame H0ComplexRegularBundle
open WPNativeHarmonicPullback WPDiskHarmonicPullback WPNativeCoverOrientation
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
theorem reflected_holomorphic (q : ℂ → ℂ)
    (hq : DifferentiableOn ℂ q {w : ℂ | 0<w.im}) :
    DifferentiableOn ℂ (fun v => -(1/2:ℂ)*conj (q (conj v))) {v : ℂ | v.im<0} := by
  intro v hv
  have hh : 0<(conj v).im := by simpa using neg_pos.mpr (show v.im<0 from hv)
  have ho : IsOpen {w : ℂ | 0<w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd := (hq.differentiableAt (ho.mem_nhds hh)).conj_conj
  have hd' : DifferentiableAt ℂ (fun v => conj (q (conj v))) v := by
    convert! hd using 1 <;> simp only [starRingEnd_self_apply]
  exact ((hd'.const_mul (-(1/2:ℂ))).differentiableWithinAt)

theorem reflected_recovery (q : ℂ) (y : ℝ)  :
    -2 * (-(1/2:ℂ)*conj q) / ((1/y^2:ℝ):ℂ) = conj q * ((y^2:ℝ):ℂ) := by
  push_cast
  field_simp

theorem reflected_weight (q : ℂ) (y : ℝ) :
    y^2*‖-(1/2:ℂ)*conj q‖=(1/2:ℝ)*‖conj q*((y^2:ℝ):ℂ)‖ := by
  rw [norm_mul,norm_neg,norm_div,norm_one,norm_ofNat,norm_conj,norm_mul,norm_conj,
    Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg y)]
  ring

theorem weighted_sup {X : Type*} [Nonempty X] (f : X→ℝ) (B : ℝ) (h : ∀x,f x≤B) :
    BddAbove (Set.range f) ∧ sSup (Set.range f)≤B := by
  have hb : BddAbove (Set.range f) := ⟨B,by rintro _ ⟨x,rfl⟩;exact h x⟩
  exact ⟨hb,csSup_le (Set.range_nonempty f) (by rintro _ ⟨x,rfl⟩;exact h x)⟩


/-- Genuine opposite half-plane, with no claims about an arbitrary filler. -/
def Lower := {v : ℂ // v.im<0}

def mirrorUpper (v : Lower) : ℍ := ⟨conj v.val,by simpa using neg_pos.mpr v.property⟩

def reflectedExpression (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
    (hr : FrameChange.Compatible rho) (pr0 : ℍ→Space)
    (F : WPNativeBeltramiComplex.fields rho) (v : ℂ) : ℂ :=
  -(1/2:ℂ)*conj (upstairsQuadratic (fieldTensor rho hr F) pr0 (conj v))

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

include sm0 hr hpos hbase hg0 hpositive in
theorem fieldCoefficient_add (F G : WPNativeBeltramiComplex.fields rho) (z : ℍ) :
    fieldCoefficient rho hr pr0 (F+G) z=fieldCoefficient rho hr pr0 F z+fieldCoefficient rho hr pr0 G z := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  rw [fieldCoefficient_phase pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive (F+G) i k z hp,
    fieldCoefficient_phase pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive F i k z hp,
    fieldCoefficient_phase pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive G i k z hp]
  change WPNativeBeltramiField.coefficients (F.val+G.val) i k _ * _ = _
  rw [WPNativeBeltramiComplex.coefficients_add]
  exact add_mul _ _ _

include sm0 hr hpos hbase hg0 hpositive in
theorem fieldCoefficient_smul (a : ℂ) (F : WPNativeBeltramiComplex.fields rho) (z : ℍ) :
    fieldCoefficient rho hr pr0 (a • F) z=a*fieldCoefficient rho hr pr0 F z := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  have hh := congrArg (fun f : WPNativeBeltramiComplex.families rho => (f : WPHarmonicNorm.LocalFamily))
    ((WPNativeBeltramiComplex.coefficientsLinearEquiv rho).map_smul a F)
  change WPNativeBeltramiField.coefficients (a • F).val=a • WPNativeBeltramiField.coefficients F.val at hh
  rw [fieldCoefficient_phase pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive (a • F) i k z hp,
    fieldCoefficient_phase pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive F i k z hp,hh]
  change (a*WPNativeBeltramiField.coefficients F.val i k _)*_=a*(_*_)
  exact mul_assoc _ _ _

/-- Exact factor two on the actual upper half-plane, independent of a Bers realization. -/
theorem reflected_recovery_at (F : WPNativeBeltramiComplex.fields rho) (z : ℍ) :
    -2*reflectedExpression rho hr pr0 F (conj (z:ℂ))/((1/z.im^2:ℝ):ℂ)=
      fieldCoefficient rho hr pr0 F z := by
  simp only [reflectedExpression,starRingEnd_self_apply]
  exact reflected_recovery _ z.im

theorem reflected_at_upper (F : WPNativeBeltramiComplex.fields rho) (z : ℍ) :
    reflectedExpression rho hr pr0 F (conj (z:ℂ))=
      -(1/2:ℂ)*fieldCoefficient rho hr pr0 F z/((z.im^2:ℝ):ℂ) := by
  simp only [reflectedExpression,starRingEnd_self_apply,fieldCoefficient,upstairsBeltrami]
  have hy : ((z.im^2:ℝ):ℂ)≠0 := by exact_mod_cast pow_ne_zero 2 (ne_of_gt z.im_pos)
  field_simp

theorem reflected_lower_value (F : WPNativeBeltramiComplex.fields rho) (v : Lower) :
    reflectedExpression rho hr pr0 F v.val=
      -(1/2:ℂ)*fieldCoefficient rho hr pr0 F (mirrorUpper v)/((v.val.im^2:ℝ):ℂ) := by
  simpa only [mirrorUpper,UpperHalfPlane.im,Complex.conj_im,neg_sq,starRingEnd_self_apply] using
    reflected_at_upper pr0 rho hr F (mirrorUpper v)

include sm0 hr hpos hbase hg0 hpositive in
theorem reflected_add (F G : WPNativeBeltramiComplex.fields rho) (v : Lower) :
    reflectedExpression rho hr pr0 (F+G) v.val=
      reflectedExpression rho hr pr0 F v.val+reflectedExpression rho hr pr0 G v.val := by
  rw [reflected_lower_value,reflected_lower_value,reflected_lower_value,
    fieldCoefficient_add pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive]
  ring

include sm0 hr hpos hbase hg0 hpositive in
theorem reflected_smul (a : ℂ) (F : WPNativeBeltramiComplex.fields rho) (v : Lower) :
    reflectedExpression rho hr pr0 (a • F) v.val=a*reflectedExpression rho hr pr0 F v.val := by
  rw [reflected_lower_value,reflected_lower_value,
    fieldCoefficient_smul pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive]
  ring

/-- Linear functions on the genuine lower domain; no physical Bers norm is installed. -/
def reflectedLinear : WPNativeBeltramiComplex.fields rho →ₗ[ℂ] (Lower→ℂ) where
  toFun F v := reflectedExpression rho hr pr0 F v.val
  map_add' F G := by
    funext v
    exact reflected_add pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive F G v
  map_smul' a F := by
    funext v
    exact reflected_smul pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive a F v

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_reflected_holomorphic (F : WPNativeBeltramiComplex.fields rho) :
    DifferentiableOn ℂ (reflectedExpression rho hr pr0 F) {v : ℂ | v.im<0} :=
  reflected_holomorphic _ (actual_upstairs_holomorphic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive (fieldTensor rho hr F))

theorem actual_weight_identity (F : WPNativeBeltramiComplex.fields rho) (v : Lower) :
    v.val.im^2*‖reflectedExpression rho hr pr0 F v.val‖=
      (1/2:ℝ)*‖fieldCoefficient rho hr pr0 F (mirrorUpper v)‖ := by
  simpa only [reflectedExpression,fieldCoefficient,upstairsBeltrami,mirrorUpper,UpperHalfPlane.im,
    Complex.conj_im,neg_sq,starRingEnd_self_apply] using
    reflected_weight (upstairsQuadratic (fieldTensor rho hr F) pr0 (conj v.val)) v.val.im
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
local notation "WP" F => LocalMaximalityWPNorm.wpNorm μ0 (WPNativeLInfinityProjection.output C rho F)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem actual_pointwise_bound (F : WPNativeBeltramiComplex.fields rho) (v : Lower) :
    v.val.im^2*‖reflectedExpression rho hr pr0 F v.val‖≤
      (1/2:ℝ)*LocalMaximalityWPNorm.evaluationConstant sys*WP F := by
  letI := HN
  rw [actual_weight_identity pr0 rho hr F v]
  have hh := WPNativeLInfinityRetraction.output_pointwise_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F (pr0 (mirrorUpper v))
  rw [WPNativeLInfinityRetraction.field_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F] at hh
  rw [fieldCoefficient_norm pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive F (mirrorUpper v)]
  nlinarith

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem actual_weight_bddAbove (F : WPNativeBeltramiComplex.fields rho) :
    BddAbove (Set.range (fun v : Lower => v.val.im^2*‖reflectedExpression rho hr pr0 F v.val‖)) := by
  refine ⟨(1/2:ℝ)*LocalMaximalityWPNorm.evaluationConstant sys*WP F,?_⟩
  rintro _ ⟨v,rfl⟩
  exact actual_pointwise_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F v

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem actual_weight_sup_bound (F : WPNativeBeltramiComplex.fields rho) :
    sSup (Set.range (fun v : Lower => v.val.im^2*‖reflectedExpression rho hr pr0 F v.val‖))≤
      (1/2:ℝ)*LocalMaximalityWPNorm.evaluationConstant sys*WP F := by
  have _hb := actual_weight_bddAbove C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F
  have hn : (Set.range (fun v : Lower => v.val.im^2*‖reflectedExpression rho hr pr0 F v.val‖)).Nonempty :=
    ⟨_,⟨⟨-I,by simp⟩,rfl⟩⟩
  apply csSup_le hn
  rintro _ ⟨v,rfl⟩
  exact actual_pointwise_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F v

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem actual_native_norm_bound (F : WPNativeBeltramiComplex.fields rho) (v : Lower) : letI := HN;
    v.val.im^2*‖reflectedExpression rho hr pr0 F v.val‖≤
      (1/2:ℝ)*LocalMaximalityWPNorm.evaluationConstant sys*‖F‖ := by
  letI := HN
  rw [WPNativeLInfinityRetraction.field_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F]
  exact actual_pointwise_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F v
end NativeBound
end Bolza.WPNativeReflectedHarmonic

run_cmd do
  for n in [
      ``Bolza.WPNativeReflectedHarmonic.reflected_holomorphic,
      ``Bolza.WPNativeReflectedHarmonic.reflected_recovery,
      ``Bolza.WPNativeReflectedHarmonic.reflected_weight,
      ``Bolza.WPNativeReflectedHarmonic.weighted_sup,
      ``Bolza.WPNativeReflectedHarmonic.Lower,
      ``Bolza.WPNativeReflectedHarmonic.mirrorUpper,
      ``Bolza.WPNativeReflectedHarmonic.reflectedExpression,
      ``Bolza.WPNativeReflectedHarmonic.fieldCoefficient_add,
      ``Bolza.WPNativeReflectedHarmonic.fieldCoefficient_smul,
      ``Bolza.WPNativeReflectedHarmonic.reflected_recovery_at,
      ``Bolza.WPNativeReflectedHarmonic.reflected_at_upper,
      ``Bolza.WPNativeReflectedHarmonic.reflected_lower_value,
      ``Bolza.WPNativeReflectedHarmonic.reflected_add,
      ``Bolza.WPNativeReflectedHarmonic.reflected_smul,
      ``Bolza.WPNativeReflectedHarmonic.reflectedLinear,
      ``Bolza.WPNativeReflectedHarmonic.actual_reflected_holomorphic,
      ``Bolza.WPNativeReflectedHarmonic.actual_weight_identity,
      ``Bolza.WPNativeReflectedHarmonic.actual_pointwise_bound,
      ``Bolza.WPNativeReflectedHarmonic.actual_weight_bddAbove,
      ``Bolza.WPNativeReflectedHarmonic.actual_weight_sup_bound,
      ``Bolza.WPNativeReflectedHarmonic.actual_native_norm_bound] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeReflectedHarmonic.reflected_holomorphic
#print axioms Bolza.WPNativeReflectedHarmonic.reflected_holomorphic
#print Bolza.WPNativeReflectedHarmonic.reflected_recovery
#print axioms Bolza.WPNativeReflectedHarmonic.reflected_recovery
#print Bolza.WPNativeReflectedHarmonic.reflected_weight
#print axioms Bolza.WPNativeReflectedHarmonic.reflected_weight
#print Bolza.WPNativeReflectedHarmonic.weighted_sup
#print axioms Bolza.WPNativeReflectedHarmonic.weighted_sup
#print Bolza.WPNativeReflectedHarmonic.Lower
#print axioms Bolza.WPNativeReflectedHarmonic.Lower
#print Bolza.WPNativeReflectedHarmonic.mirrorUpper
#print axioms Bolza.WPNativeReflectedHarmonic.mirrorUpper
#print Bolza.WPNativeReflectedHarmonic.reflectedExpression
#print axioms Bolza.WPNativeReflectedHarmonic.reflectedExpression
#print Bolza.WPNativeReflectedHarmonic.fieldCoefficient_add
#print axioms Bolza.WPNativeReflectedHarmonic.fieldCoefficient_add
#print Bolza.WPNativeReflectedHarmonic.fieldCoefficient_smul
#print axioms Bolza.WPNativeReflectedHarmonic.fieldCoefficient_smul
#print Bolza.WPNativeReflectedHarmonic.reflected_recovery_at
#print axioms Bolza.WPNativeReflectedHarmonic.reflected_recovery_at
#print Bolza.WPNativeReflectedHarmonic.reflected_at_upper
#print axioms Bolza.WPNativeReflectedHarmonic.reflected_at_upper
#print Bolza.WPNativeReflectedHarmonic.reflected_lower_value
#print axioms Bolza.WPNativeReflectedHarmonic.reflected_lower_value
#print Bolza.WPNativeReflectedHarmonic.reflected_add
#print axioms Bolza.WPNativeReflectedHarmonic.reflected_add
#print Bolza.WPNativeReflectedHarmonic.reflected_smul
#print axioms Bolza.WPNativeReflectedHarmonic.reflected_smul
#print Bolza.WPNativeReflectedHarmonic.reflectedLinear
#print axioms Bolza.WPNativeReflectedHarmonic.reflectedLinear
#print Bolza.WPNativeReflectedHarmonic.actual_reflected_holomorphic
#print axioms Bolza.WPNativeReflectedHarmonic.actual_reflected_holomorphic
#print Bolza.WPNativeReflectedHarmonic.actual_weight_identity
#print axioms Bolza.WPNativeReflectedHarmonic.actual_weight_identity
#print Bolza.WPNativeReflectedHarmonic.actual_pointwise_bound
#print axioms Bolza.WPNativeReflectedHarmonic.actual_pointwise_bound
#print Bolza.WPNativeReflectedHarmonic.actual_weight_bddAbove
#print axioms Bolza.WPNativeReflectedHarmonic.actual_weight_bddAbove
#print Bolza.WPNativeReflectedHarmonic.actual_weight_sup_bound
#print axioms Bolza.WPNativeReflectedHarmonic.actual_weight_sup_bound
#print Bolza.WPNativeReflectedHarmonic.actual_native_norm_bound
#print axioms Bolza.WPNativeReflectedHarmonic.actual_native_norm_bound
