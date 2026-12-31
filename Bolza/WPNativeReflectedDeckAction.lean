/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeReflectedHarmonic
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Bolza.WPNativeReflectedDeckAction
open Complex Set Topology Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame H0ComplexRegularBundle
open WPNativeReflectedHarmonic WPNativeQuadraticPullback WPNativeHarmonicPullback
open WPNativeCoverOrientation WPNativeComplexDeckAction WPNativeComplexCover
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
@[instance_reducible]
def lowerTopology : TopologicalSpace Lower := inferInstanceAs (TopologicalSpace {v : ℂ // v.im<0})
attribute [local instance] lowerTopology

def mirrorLower (z : ℍ) : Lower := ⟨conj (z:ℂ),by simpa using neg_neg_of_pos z.im_pos⟩
theorem upper_lower (z : ℍ) : mirrorUpper (mirrorLower z)=z := by
  apply UpperHalfPlane.ext
  simp only [mirrorUpper,mirrorLower,starRingEnd_self_apply]
theorem lower_upper (v : Lower) : mirrorLower (mirrorUpper v)=v := by
  apply Subtype.ext
  simp only [mirrorUpper,mirrorLower,starRingEnd_self_apply]
def reflectionEquiv : Lower≃ℍ where
  toFun := mirrorUpper
  invFun := mirrorLower
  left_inv := lower_upper
  right_inv := upper_lower

theorem mirrorUpper_injective : Function.Injective mirrorUpper := reflectionEquiv.injective

def deckEquiv (g : ℍ≃ᵢℍ) : Lower≃Lower :=
  reflectionEquiv.trans (g.toEquiv.trans reflectionEquiv.symm)
theorem mirror_deck (g : ℍ≃ᵢℍ) (v : Lower) :
    mirrorUpper (deckEquiv g v)=g (mirrorUpper v) := upper_lower _
theorem deck_one : deckEquiv 1=Equiv.refl Lower := by
  apply Equiv.ext
  intro v
  apply mirrorUpper_injective
  rw [mirror_deck]
  rfl
theorem deck_mul (g h : ℍ≃ᵢℍ) :
    deckEquiv (g*h)=(deckEquiv h).trans (deckEquiv g) := by
  apply Equiv.ext
  intro v
  apply mirrorUpper_injective
  simp only [Equiv.trans_apply,mirror_deck]
  rfl
theorem deck_left_inv (g : ℍ≃ᵢℍ) (v : Lower) :
    deckEquiv g⁻¹ (deckEquiv g v)=v := by
  apply mirrorUpper_injective
  rw [mirror_deck,mirror_deck]
  exact g.symm_apply_apply _
theorem deck_right_inv (g : ℍ≃ᵢℍ) (v : Lower) :
    deckEquiv g (deckEquiv g⁻¹ v)=v := by
  apply mirrorUpper_injective
  rw [mirror_deck,mirror_deck]
  exact g.apply_symm_apply _
theorem deck_inv (g : ℍ≃ᵢℍ) : deckEquiv g⁻¹=(deckEquiv g).symm := by
  apply Equiv.ext
  intro v
  apply (deckEquiv g).injective
  rw [deck_right_inv,Equiv.apply_symm_apply]

def lowerExpression (g : ℍ→ℍ) : ℂ→ℂ := fun v=>conj (upperExpression g (conj v))
theorem expression_apply (g : ℍ≃ᵢℍ) (v : Lower) :
    lowerExpression g v.val=(deckEquiv g v).val := by
  change conj (g (UpperHalfPlane.ofComplex (mirrorUpper v)):ℂ)=_
  rw [UpperHalfPlane.ofComplex_apply]
  rfl

theorem lower_hasDerivAt (g : ℍ≃ᵢℍ) (v : Lower) (a : ℂ)
    (h : HasDerivAt (upperExpression g) a (mirrorUpper v:ℂ)) :
    HasDerivAt (lowerExpression g) (conj a) v.val := by
  have hh := h.conj_conj
  convert! hh using 1 <;> simp only [lowerExpression,mirrorUpper,starRingEnd_self_apply]

theorem scalar_covariance (q t a : ℂ) (h : t*a^2=q) :
    (-(1/2:ℂ)*conj t)*(conj a)^2=-(1/2:ℂ)*conj q := by
  have hh := congrArg conj h
  simp only [map_mul,map_pow] at hh
  calc
    _=-(1/2:ℂ)*(conj t*(conj a)^2) := by ring
    _=_ := by rw [hh]

theorem lower_val_continuous : Continuous (fun v : Lower=>v.val) := by
  change Continuous (Subtype.val : {v : ℂ // v.im<0}→ℂ)
  exact continuous_subtypeVal

theorem lower_continuous (g : ℍ≃ᵢℍ)
    (h : DifferentiableOn ℂ (lowerExpression g) {v : ℂ | v.im<0}) :
    Continuous (deckEquiv g) := by
  have hc := h.continuousOn.comp_continuous lower_val_continuous (fun v : Lower=>v.property)
  have hc' : Continuous (fun v : Lower=>(deckEquiv g v).val) := by
    simpa only [Function.comp_def,expression_apply] using hc
  exact hc'.subtype_mk _


theorem deckEquiv_apply (g : ℍ≃ᵢℍ) (v : Lower) :
    (deckEquiv g v).val=conj (g (mirrorUpper v):ℂ) := rfl

/-- Actual derivative transported to the genuine opposite half-plane. -/
def mirrorDerivative (g : ℍ≃ᵢℍ) (v : Lower) : ℂ :=
  conj (deckDerivative g (mirrorUpper v))

section Native
variable (pr0 : ℍ→Space)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)
  (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (e0 : ThinPartEmbeddedCollar.Ambient Γ0 ≃ₜ Space)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)

variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
  (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
  (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
  (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
    (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z w))
  (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)


include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_lower_hasDerivAt (g : Γ0) (v : Lower) :
    HasDerivAt (lowerExpression (g : ℍ≃ᵢℍ)) (mirrorDerivative (g : ℍ≃ᵢℍ) v) v.val :=
  lower_hasDerivAt (g : ℍ≃ᵢℍ) v _
    (actual_deck_hasDerivAt pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g (mirrorUpper v))

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_lower_deriv (g : Γ0) (v : Lower) :
    deriv (lowerExpression (g : ℍ≃ᵢℍ)) v.val=mirrorDerivative (g : ℍ≃ᵢℍ) v :=
  (actual_lower_hasDerivAt pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g v).deriv

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_lower_derivative_ne_zero (g : Γ0) (v : Lower) :
    mirrorDerivative (g : ℍ≃ᵢℍ) v≠0 := by
  intro hh
  apply actual_deck_derivative_ne_zero pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g (mirrorUpper v)
  simpa only [mirrorDerivative,starRingEnd_self_apply,map_zero] using congrArg conj hh

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_lower_holomorphic (g : Γ0) :
    DifferentiableOn ℂ (lowerExpression (g : ℍ≃ᵢℍ)) {v : ℂ | v.im<0} := by
  intro v hv
  exact (actual_lower_hasDerivAt pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g ⟨v,hv⟩).differentiableAt.differentiableWithinAt

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_inverse_lower_holomorphic (g : Γ0) :
    DifferentiableOn ℂ (lowerExpression (g : ℍ≃ᵢℍ).symm) {v : ℂ | v.im<0} :=
  actual_lower_holomorphic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g⁻¹

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_lower_analytic (g : Γ0) :
    AnalyticOnNhd ℂ (lowerExpression (g : ℍ≃ᵢℍ)) {v : ℂ | v.im<0} :=
  (actual_lower_holomorphic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g).analyticOnNhd
    (isOpen_lt Complex.continuous_im continuous_const)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_lower_continuous (g : Γ0) : Continuous (deckEquiv (g : ℍ≃ᵢℍ)) :=
  lower_continuous (g : ℍ≃ᵢℍ)
    (actual_lower_holomorphic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g)

/-- SAME actual point equivalence on the actual subtype topology, with its inverse. -/
def deckHomeomorph (g : Γ0) : Lower≃ₜLower where
  toEquiv := deckEquiv (g : ℍ≃ᵢℍ)
  continuous_toFun := actual_lower_continuous pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g
  continuous_invFun := by
    change Continuous ((deckEquiv (g : ℍ≃ᵢℍ)).symm)
    rw [←deck_inv]
    exact actual_lower_continuous pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g⁻¹

theorem deckHomeomorph_apply (g : Γ0) (v : Lower) :
    deckHomeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g v=
      deckEquiv (g : ℍ≃ᵢℍ) v := rfl

theorem deckHomeomorph_inverse_apply (g : Γ0) (v : Lower) :
    (deckHomeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g).symm v=
      deckEquiv (g : ℍ≃ᵢℍ)⁻¹ v := by
  change (deckEquiv (g : ℍ≃ᵢℍ)).symm v=_
  rw [deck_inv]

theorem deckHomeomorph_toEquiv (g : Γ0) :
    (deckHomeomorph pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g).toEquiv=
      deckEquiv (g : ℍ≃ᵢℍ) := rfl

include ep0 in
theorem actual_mirror_quotient_invariant (g : Γ0) (v : Lower) :
    pr0 (mirrorUpper (deckEquiv (g : ℍ≃ᵢℍ) v))=pr0 (mirrorUpper v) := by
  rw [mirror_deck]
  exact actual_deck_invariant Γ0 pr0 e0 ep0 g (mirrorUpper v)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_reflected_covariance (F : WPNativeBeltramiComplex.fields rho) (g : Γ0) (v : Lower) :
    reflectedExpression rho hr pr0 F (deckEquiv (g : ℍ≃ᵢℍ) v).val*
      (mirrorDerivative (g : ℍ≃ᵢℍ) v)^2=reflectedExpression rho hr pr0 F v.val := by
  change (-(1/2:ℂ)*conj (WPDiskHarmonicPullback.upstairsQuadratic (fieldTensor rho hr F) pr0
      (mirrorUpper (deckEquiv (g : ℍ≃ᵢℍ) v):ℂ)))*
      (conj (deckDerivative (g : ℍ≃ᵢℍ) (mirrorUpper v)))^2=
    -(1/2:ℂ)*conj (WPDiskHarmonicPullback.upstairsQuadratic (fieldTensor rho hr F) pr0 (mirrorUpper v:ℂ))
  rw [mirror_deck]
  apply scalar_covariance
  rw [tensor_pullback_eq pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive,
    tensor_pullback_eq pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive]
  exact pullback_covariant pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive (fieldTensor rho hr F) g (mirrorUpper v)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_mirror_density (g : Γ0) (v : Lower) :
    ‖mirrorDerivative (g : ℍ≃ᵢℍ) v‖^2/(deckEquiv (g : ℍ≃ᵢℍ) v).val.im^2=1/v.val.im^2 := by
  simpa only [mirrorDerivative,norm_conj,deckEquiv_apply,Complex.conj_im,mirrorUpper,UpperHalfPlane.im,neg_sq] using
    actual_deck_density pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive Γ0 e0 ep0 g (mirrorUpper v)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_weight_invariant (F : WPNativeBeltramiComplex.fields rho) (g : Γ0) (v : Lower) :
    (deckEquiv (g : ℍ≃ᵢℍ) v).val.im^2*‖reflectedExpression rho hr pr0 F (deckEquiv (g : ℍ≃ᵢℍ) v).val‖=
      v.val.im^2*‖reflectedExpression rho hr pr0 F v.val‖ := by
  rw [actual_weight_identity pr0 rho hr F (deckEquiv (g : ℍ≃ᵢℍ) v),
    actual_weight_identity pr0 rho hr F v,mirror_deck,
    fieldCoefficient_norm pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive F ((g : ℍ≃ᵢℍ) (mirrorUpper v)),
    fieldCoefficient_norm pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive F (mirrorUpper v),
    actual_deck_invariant Γ0 pr0 e0 ep0 g (mirrorUpper v)]
end Native
end Bolza.WPNativeReflectedDeckAction

run_cmd do
  for n in [
      ``Bolza.WPNativeReflectedDeckAction.lowerTopology,
      ``Bolza.WPNativeReflectedDeckAction.mirrorLower,
      ``Bolza.WPNativeReflectedDeckAction.upper_lower,
      ``Bolza.WPNativeReflectedDeckAction.lower_upper,
      ``Bolza.WPNativeReflectedDeckAction.reflectionEquiv,
      ``Bolza.WPNativeReflectedDeckAction.mirrorUpper_injective,
      ``Bolza.WPNativeReflectedDeckAction.deckEquiv,
      ``Bolza.WPNativeReflectedDeckAction.mirror_deck,
      ``Bolza.WPNativeReflectedDeckAction.deck_one,
      ``Bolza.WPNativeReflectedDeckAction.deck_mul,
      ``Bolza.WPNativeReflectedDeckAction.deck_left_inv,
      ``Bolza.WPNativeReflectedDeckAction.deck_right_inv,
      ``Bolza.WPNativeReflectedDeckAction.deck_inv,
      ``Bolza.WPNativeReflectedDeckAction.lowerExpression,
      ``Bolza.WPNativeReflectedDeckAction.expression_apply,
      ``Bolza.WPNativeReflectedDeckAction.lower_hasDerivAt,
      ``Bolza.WPNativeReflectedDeckAction.scalar_covariance,
      ``Bolza.WPNativeReflectedDeckAction.lower_val_continuous,
      ``Bolza.WPNativeReflectedDeckAction.lower_continuous,
      ``Bolza.WPNativeReflectedDeckAction.deckEquiv_apply,
      ``Bolza.WPNativeReflectedDeckAction.mirrorDerivative,
      ``Bolza.WPNativeReflectedDeckAction.actual_lower_hasDerivAt,
      ``Bolza.WPNativeReflectedDeckAction.actual_lower_deriv,
      ``Bolza.WPNativeReflectedDeckAction.actual_lower_derivative_ne_zero,
      ``Bolza.WPNativeReflectedDeckAction.actual_lower_holomorphic,
      ``Bolza.WPNativeReflectedDeckAction.actual_inverse_lower_holomorphic,
      ``Bolza.WPNativeReflectedDeckAction.actual_lower_analytic,
      ``Bolza.WPNativeReflectedDeckAction.actual_lower_continuous,
      ``Bolza.WPNativeReflectedDeckAction.deckHomeomorph,
      ``Bolza.WPNativeReflectedDeckAction.deckHomeomorph_apply,
      ``Bolza.WPNativeReflectedDeckAction.deckHomeomorph_inverse_apply,
      ``Bolza.WPNativeReflectedDeckAction.deckHomeomorph_toEquiv,
      ``Bolza.WPNativeReflectedDeckAction.actual_mirror_quotient_invariant,
      ``Bolza.WPNativeReflectedDeckAction.actual_reflected_covariance,
      ``Bolza.WPNativeReflectedDeckAction.actual_mirror_density,
      ``Bolza.WPNativeReflectedDeckAction.actual_weight_invariant] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeReflectedDeckAction.lowerTopology
#print axioms Bolza.WPNativeReflectedDeckAction.lowerTopology
#print Bolza.WPNativeReflectedDeckAction.mirrorLower
#print axioms Bolza.WPNativeReflectedDeckAction.mirrorLower
#print Bolza.WPNativeReflectedDeckAction.upper_lower
#print axioms Bolza.WPNativeReflectedDeckAction.upper_lower
#print Bolza.WPNativeReflectedDeckAction.lower_upper
#print axioms Bolza.WPNativeReflectedDeckAction.lower_upper
#print Bolza.WPNativeReflectedDeckAction.reflectionEquiv
#print axioms Bolza.WPNativeReflectedDeckAction.reflectionEquiv
#print Bolza.WPNativeReflectedDeckAction.mirrorUpper_injective
#print axioms Bolza.WPNativeReflectedDeckAction.mirrorUpper_injective
#print Bolza.WPNativeReflectedDeckAction.deckEquiv
#print axioms Bolza.WPNativeReflectedDeckAction.deckEquiv
#print Bolza.WPNativeReflectedDeckAction.mirror_deck
#print axioms Bolza.WPNativeReflectedDeckAction.mirror_deck
#print Bolza.WPNativeReflectedDeckAction.deck_one
#print axioms Bolza.WPNativeReflectedDeckAction.deck_one
#print Bolza.WPNativeReflectedDeckAction.deck_mul
#print axioms Bolza.WPNativeReflectedDeckAction.deck_mul
#print Bolza.WPNativeReflectedDeckAction.deck_left_inv
#print axioms Bolza.WPNativeReflectedDeckAction.deck_left_inv
#print Bolza.WPNativeReflectedDeckAction.deck_right_inv
#print axioms Bolza.WPNativeReflectedDeckAction.deck_right_inv
#print Bolza.WPNativeReflectedDeckAction.deck_inv
#print axioms Bolza.WPNativeReflectedDeckAction.deck_inv
#print Bolza.WPNativeReflectedDeckAction.lowerExpression
#print axioms Bolza.WPNativeReflectedDeckAction.lowerExpression
#print Bolza.WPNativeReflectedDeckAction.expression_apply
#print axioms Bolza.WPNativeReflectedDeckAction.expression_apply
#print Bolza.WPNativeReflectedDeckAction.lower_hasDerivAt
#print axioms Bolza.WPNativeReflectedDeckAction.lower_hasDerivAt
#print Bolza.WPNativeReflectedDeckAction.scalar_covariance
#print axioms Bolza.WPNativeReflectedDeckAction.scalar_covariance
#print Bolza.WPNativeReflectedDeckAction.lower_val_continuous
#print axioms Bolza.WPNativeReflectedDeckAction.lower_val_continuous
#print Bolza.WPNativeReflectedDeckAction.lower_continuous
#print axioms Bolza.WPNativeReflectedDeckAction.lower_continuous
#print Bolza.WPNativeReflectedDeckAction.deckEquiv_apply
#print axioms Bolza.WPNativeReflectedDeckAction.deckEquiv_apply
#print Bolza.WPNativeReflectedDeckAction.mirrorDerivative
#print axioms Bolza.WPNativeReflectedDeckAction.mirrorDerivative
#print Bolza.WPNativeReflectedDeckAction.actual_lower_hasDerivAt
#print axioms Bolza.WPNativeReflectedDeckAction.actual_lower_hasDerivAt
#print Bolza.WPNativeReflectedDeckAction.actual_lower_deriv
#print axioms Bolza.WPNativeReflectedDeckAction.actual_lower_deriv
#print Bolza.WPNativeReflectedDeckAction.actual_lower_derivative_ne_zero
#print axioms Bolza.WPNativeReflectedDeckAction.actual_lower_derivative_ne_zero
#print Bolza.WPNativeReflectedDeckAction.actual_lower_holomorphic
#print axioms Bolza.WPNativeReflectedDeckAction.actual_lower_holomorphic
#print Bolza.WPNativeReflectedDeckAction.actual_inverse_lower_holomorphic
#print axioms Bolza.WPNativeReflectedDeckAction.actual_inverse_lower_holomorphic
#print Bolza.WPNativeReflectedDeckAction.actual_lower_analytic
#print axioms Bolza.WPNativeReflectedDeckAction.actual_lower_analytic
#print Bolza.WPNativeReflectedDeckAction.actual_lower_continuous
#print axioms Bolza.WPNativeReflectedDeckAction.actual_lower_continuous
#print Bolza.WPNativeReflectedDeckAction.deckHomeomorph
#print axioms Bolza.WPNativeReflectedDeckAction.deckHomeomorph
#print Bolza.WPNativeReflectedDeckAction.deckHomeomorph_apply
#print axioms Bolza.WPNativeReflectedDeckAction.deckHomeomorph_apply
#print Bolza.WPNativeReflectedDeckAction.deckHomeomorph_inverse_apply
#print axioms Bolza.WPNativeReflectedDeckAction.deckHomeomorph_inverse_apply
#print Bolza.WPNativeReflectedDeckAction.deckHomeomorph_toEquiv
#print axioms Bolza.WPNativeReflectedDeckAction.deckHomeomorph_toEquiv
#print Bolza.WPNativeReflectedDeckAction.actual_mirror_quotient_invariant
#print axioms Bolza.WPNativeReflectedDeckAction.actual_mirror_quotient_invariant
#print Bolza.WPNativeReflectedDeckAction.actual_reflected_covariance
#print axioms Bolza.WPNativeReflectedDeckAction.actual_reflected_covariance
#print Bolza.WPNativeReflectedDeckAction.actual_mirror_density
#print axioms Bolza.WPNativeReflectedDeckAction.actual_mirror_density
#print Bolza.WPNativeReflectedDeckAction.actual_weight_invariant
#print axioms Bolza.WPNativeReflectedDeckAction.actual_weight_invariant
