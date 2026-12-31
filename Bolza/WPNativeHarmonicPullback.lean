/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeQuadraticPullback
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Bolza.WPNativeHarmonicPullback
open Complex Set Topology Filter Bundle
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame H0ComplexRegularBundle
open WPNativeCoverDifferential WPNativeCoverOrientation WPNativeQuadraticPullback
open WPDiskHarmonicPullback
local notation "CC" => 𝓘(ℂ,ℂ)
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
theorem density_chain (r y t : ℝ) (d e a : ℂ)
    (hd : r*‖d‖^2=1/y^2) (he : r*‖e‖^2=1/t^2) (hc : e*a=d) :
    ‖a‖^2/t^2=1/y^2 := by
  calc
    _=(r*‖e‖^2)*‖a‖^2 := by rw [he];ring
    _=r*‖e*a‖^2 := by rw [norm_mul,mul_pow];ring
    _=1/y^2 := by rw [hc,hd]

theorem normalized_covariance (q t a : ℂ) (y v : ℝ)
    (hy : y≠0) (hv : v≠0) (ha : a≠0)
    (hq : t*a^2=q) (hd : ‖a‖^2/v^2=1/y^2) :
    (conj t*(v^2:ℂ))*conj a/a=conj q*(y^2:ℂ) := by
  have hn : (‖a‖:ℂ)^2=conj a*a := by
    rw [← Complex.ofReal_pow,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  have hh : v^2=‖a‖^2*y^2 := by
    have h := (div_eq_div_iff (pow_ne_zero 2 hv) (pow_ne_zero 2 hy)).mp hd
    nlinarith
  have hhC : (v^2:ℂ)=(‖a‖:ℂ)^2*(y^2:ℂ) := by exact_mod_cast hh
  rw [← hq,map_mul,map_pow,hhC,hn]
  field_simp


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
local notation "HA" => WPNativeComplexCover.actual_complex_analytic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive

include sm0 hr hpos hbase hg0 hpositive in
theorem tensor_pullback_eq (s : RegularTensorSection) (z : ℍ) :
    upstairsQuadratic s pr0 (z:ℂ)=pullback pr0 s z := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  have hf := (coverMap_complex_at pr0 HA (z:ℂ) z.im_pos).mdifferentiableAt (by simp)
  have hp' : coverMap pr0 (z:ℂ)∈(chart i k).source := by
    simpa only [coverMap,UpperHalfPlane.ofComplex_apply] using hp
  rw [upstairsQuadratic,pullCoefficient_chart s (coverMap pr0) (z:ℂ) hf i k hp']
  simp only [coverMap,UpperHalfPlane.ofComplex_apply]
  change coefficientAt s i k (pr0 z)*(deriv (coverExpression pr0 i k) (z:ℂ))^2=_
  rw [coverExpression_deriv pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp]
  exact (pullback_in_chart pr0 s i k z hp).symm

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_upstairs_holomorphic (s : RegularTensorSection) :
    DifferentiableOn ℂ (upstairsQuadratic s pr0) {w : ℂ | 0<w.im} :=
  upstairs_holomorphic s pr0 HA

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_disk_holomorphic (s : RegularTensorSection) (z : ℍ) :
    DifferentiableOn ℂ (diskQuadratic s pr0 z) (Metric.ball 0 1) :=
  disk_holomorphic s pr0 HA z

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_disk_square (s : RegularTensorSection) (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    diskQuadratic s pr0 z u=pullback pr0 s (ThinPartCayleySchwarz.fromDisk z u)*
      (((z:ℂ)-conj (z:ℂ))/(1-u)^2)^2 := by
  rw [disk_quadratic_square s pr0 HA z u hu,tensor_pullback_eq pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive]

include hr hbase hg0 in
theorem actual_cover_density (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) :
    rho i k ⟨pr0 z,hp⟩*‖coordinateDifferential pr0 i k z hp 1‖^2=1/z.im^2 := by
  simpa only [real_inner_self_eq_norm_sq,norm_one,one_pow] using
    metric_identity pr0 C rho hr g0 hbase hg0 hp (1:ℂ) (1:ℂ)

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_upstairs_phase (s : RegularTensorSection) (i : Bool) (k : Kind) (z : ℍ)
    (hp : pr0 z∈(chart i k).source) :
    upstairsBeltrami s pr0 z=localBeltrami s rho i k ⟨pr0 z,hp⟩*
      (conj (coordinateDifferential pr0 i k z hp 1)/coordinateDifferential pr0 i k z hp 1) := by
  let d := coordinateDifferential pr0 i k z hp 1
  let r := rho i k ⟨pr0 z,hp⟩
  have hd := actual_cover_density pr0 C rho hr g0 hbase hg0 i k z hp
  have hi : (((r*‖d‖^2:ℝ):ℂ))⁻¹=((z.im^2:ℝ):ℂ) := by
    rw [hd,Complex.ofReal_div,Complex.ofReal_one,inv_div,div_one]
  rw [upstairsBeltrami,tensor_pullback_eq pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive,
    pullback_in_chart pr0 s i k z hp]
  change conj (coefficientAt s i k (pr0 z)*d^2)*((z.im^2:ℝ):ℂ)=_
  calc
    _=conj (coefficientAt s i k (pr0 z)*d^2)/((r*‖d‖^2:ℝ):ℂ) := by rw [div_eq_mul_inv,hi]
    _=(conj d/d)*(conj (coefficientAt s i k (pr0 z))/(r:ℂ)) :=
      normalized_pullback _ d r (ne_of_gt (hpos i k ⟨pr0 z,hp⟩))
        (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp)
    _=_ := mul_comm _ _

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_upstairs_norm (s : RegularTensorSection) (z : ℍ) :
    ‖upstairsBeltrami s pr0 z‖=‖BeltramiEnergy.selected C (localBeltrami s rho) (pr0 z)‖ := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  rw [actual_upstairs_phase pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive s i k z hp,
    norm_mul,phase_norm _ (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp),mul_one]
  exact (BeltramiEnergy.selected_norm_in_chart C _ (localBeltrami_compatible s rho hr hpos) i k _ hp).symm

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_disk_phase (s : RegularTensorSection) (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    WPDiskMeanValue.coefficient (diskQuadratic s pr0 z) u=
      (conj (((z:ℂ)-conj (z:ℂ))/(1-u)^2)/(((z:ℂ)-conj (z:ℂ))/(1-u)^2))*
        upstairsBeltrami s pr0 (ThinPartCayleySchwarz.fromDisk z u) :=
  disk_coefficient_phase s pr0 HA z u hu

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_disk_norm (s : RegularTensorSection) (z : ℍ) (u : ℂ) (hu : ‖u‖<1) :
    ‖WPDiskMeanValue.coefficient (diskQuadratic s pr0 z) u‖=
      ‖BeltramiEnergy.selected C (localBeltrami s rho) (pr0 (ThinPartCayleySchwarz.fromDisk z u))‖ :=
  disk_norm_native s C rho hr hpos g0 hbase pr0 HA hg0 z u hu

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_disk_center (s : RegularTensorSection) (z : ℍ) :
    WPDiskMeanValue.coefficient (diskQuadratic s pr0 z) 0= -upstairsBeltrami s pr0 z :=
  disk_coefficient_zero s pr0 HA z

variable (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (e0 : ThinPartEmbeddedCollar.Ambient Γ0 ≃ₜ Space)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)

include sm0 ep0 hr hpos hbase hg0 hpositive in
/-- Actual cover metric scales and the actual derivative chain derive the group density. -/
theorem actual_deck_density (g : Γ0) (z : ℍ) :
    ‖deckDerivative (g : ℍ≃ᵢℍ) z‖^2/((g : ℍ≃ᵢℍ) z).im^2=1/z.im^2 := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  have he := WPNativeComplexCover.actual_deck_invariant Γ0 pr0 e0 ep0 g z
  have hpg : pr0 ((g : ℍ≃ᵢℍ) z)∈(chart i k).source := he.symm ▸ hp
  have hrho : rho i k ⟨pr0 ((g : ℍ≃ᵢℍ) z),hpg⟩=rho i k ⟨pr0 z,hp⟩ :=
    congrArg (rho i k) (Subtype.ext he)
  have hgz := actual_cover_density pr0 C rho hr g0 hbase hg0 i k ((g : ℍ≃ᵢℍ) z) hpg
  rw [hrho] at hgz
  exact density_chain _ _ _ _ _ _ (actual_cover_density pr0 C rho hr g0 hbase hg0 i k z hp) hgz
    (actual_derivative_chain pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g i k z hp hpg)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_upstairs_covariance (s : RegularTensorSection) (g : Γ0) (z : ℍ) :
    upstairsBeltrami s pr0 ((g : ℍ≃ᵢℍ) z)*
      conj (deckDerivative (g : ℍ≃ᵢℍ) z)/deckDerivative (g : ℍ≃ᵢℍ) z=upstairsBeltrami s pr0 z := by
  rw [upstairsBeltrami,upstairsBeltrami,
    tensor_pullback_eq pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive,
    tensor_pullback_eq pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive]
  simpa only [Complex.ofReal_pow] using normalized_covariance _ _ _ _ _ (ne_of_gt z.im_pos) (ne_of_gt ((g : ℍ≃ᵢℍ) z).im_pos)
    (actual_deck_derivative_ne_zero pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g z)
    (pullback_covariant pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive s g z)
    (actual_deck_density pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive Γ0 e0 ep0 g z)
end Native

section Independent
variable (rho : ∀ i k,FrameRegularity.Patch i k→ℝ) (hr : FrameChange.Compatible rho)
/-- Actual whole inverse of the independent harmonic field, not an image definition. -/
def fieldTensor (F : WPNativeBeltramiComplex.fields rho) : RegularTensorSection :=
  WPHarmonicTensorAdmission.regularTensor (WPNativeBeltramiField.coefficients F.val) rho hr
    (WPNativeBeltramiField.compatible F.val F.property.1) F.property.2

variable (hpos : ∀ i k p,0<rho i k p)
include hpos in
theorem fieldTensor_coefficients (F : WPNativeBeltramiComplex.fields rho) :
    localBeltrami (fieldTensor rho hr F) rho=WPNativeBeltramiField.coefficients F.val :=
  WPHarmonicTensorAdmission.local_recovery_family (WPNativeBeltramiField.coefficients F.val) rho hr
    (WPNativeBeltramiField.compatible F.val F.property.1) F.property.2 hpos

theorem fieldTensor_recovery (F : WPNativeBeltramiComplex.fields rho) :
    WPNativeLInfinityAnnihilator.regularField rho hr hpos (fieldTensor rho hr F)=F := by
  apply (WPNativeBeltramiComplex.coefficientsAddEquiv rho).injective
  apply Subtype.ext
  change WPNativeBeltramiField.coefficients _=WPNativeBeltramiField.coefficients F.val
  rw [WPNativeLInfinityAnnihilator.regularField_coefficients,fieldTensor_coefficients rho hr hpos F]

/-- Normalized pullback of EVERY independent genuinely harmonic field. -/
def fieldCoefficient (pr0 : ℍ→Space) (F : WPNativeBeltramiComplex.fields rho) : ℍ→ℂ :=
  upstairsBeltrami (fieldTensor rho hr F) pr0
end Independent

section AllFields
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
theorem fieldCoefficient_phase (F : WPNativeBeltramiComplex.fields rho)
    (i : Bool) (k : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source) :
    fieldCoefficient rho hr pr0 F z=WPNativeBeltramiField.coefficients F.val i k ⟨pr0 z,hp⟩*
      (conj (coordinateDifferential pr0 i k z hp 1)/coordinateDifferential pr0 i k z hp 1) := by
  unfold fieldCoefficient
  rw [actual_upstairs_phase pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive,
    fieldTensor_coefficients rho hr hpos F]

include sm0 hr hpos hbase hg0 hpositive in
theorem fieldCoefficient_norm (F : WPNativeBeltramiComplex.fields rho) (z : ℍ) :
    ‖fieldCoefficient rho hr pr0 F z‖=‖WPNativeLInfinityProjection.output C rho F (pr0 z)‖ := by
  unfold fieldCoefficient WPNativeLInfinityProjection.output
  rw [actual_upstairs_norm pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive,
    fieldTensor_coefficients rho hr hpos F]

include sm0 hr hpos hbase hg0 hpositive in
theorem field_disk_center (F : WPNativeBeltramiComplex.fields rho) (z : ℍ) :
    WPDiskMeanValue.coefficient (diskQuadratic (fieldTensor rho hr F) pr0 z) 0=
      -fieldCoefficient rho hr pr0 F z :=
  actual_disk_center pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive (fieldTensor rho hr F) z

variable (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (e0 : ThinPartEmbeddedCollar.Ambient Γ0 ≃ₜ Space)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)
include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem fieldCoefficient_covariance (F : WPNativeBeltramiComplex.fields rho) (g : Γ0) (z : ℍ) :
    fieldCoefficient rho hr pr0 F ((g : ℍ≃ᵢℍ) z)*
      conj (deckDerivative (g : ℍ≃ᵢℍ) z)/deckDerivative (g : ℍ≃ᵢℍ) z=fieldCoefficient rho hr pr0 F z :=
  actual_upstairs_covariance pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive Γ0 e0 ep0 (fieldTensor rho hr F) g z
end AllFields
end Bolza.WPNativeHarmonicPullback

run_cmd do
  for n in [
      ``Bolza.WPNativeHarmonicPullback.density_chain,
      ``Bolza.WPNativeHarmonicPullback.normalized_covariance,
      ``Bolza.WPNativeHarmonicPullback.tensor_pullback_eq,
      ``Bolza.WPNativeHarmonicPullback.actual_upstairs_holomorphic,
      ``Bolza.WPNativeHarmonicPullback.actual_disk_holomorphic,
      ``Bolza.WPNativeHarmonicPullback.actual_disk_square,
      ``Bolza.WPNativeHarmonicPullback.actual_cover_density,
      ``Bolza.WPNativeHarmonicPullback.actual_upstairs_phase,
      ``Bolza.WPNativeHarmonicPullback.actual_upstairs_norm,
      ``Bolza.WPNativeHarmonicPullback.actual_disk_phase,
      ``Bolza.WPNativeHarmonicPullback.actual_disk_norm,
      ``Bolza.WPNativeHarmonicPullback.actual_disk_center,
      ``Bolza.WPNativeHarmonicPullback.actual_deck_density,
      ``Bolza.WPNativeHarmonicPullback.actual_upstairs_covariance,
      ``Bolza.WPNativeHarmonicPullback.fieldTensor,
      ``Bolza.WPNativeHarmonicPullback.fieldTensor_coefficients,
      ``Bolza.WPNativeHarmonicPullback.fieldTensor_recovery,
      ``Bolza.WPNativeHarmonicPullback.fieldCoefficient,
      ``Bolza.WPNativeHarmonicPullback.fieldCoefficient_phase,
      ``Bolza.WPNativeHarmonicPullback.fieldCoefficient_norm,
      ``Bolza.WPNativeHarmonicPullback.field_disk_center,
      ``Bolza.WPNativeHarmonicPullback.fieldCoefficient_covariance] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeHarmonicPullback.density_chain
#print axioms Bolza.WPNativeHarmonicPullback.density_chain
#print Bolza.WPNativeHarmonicPullback.normalized_covariance
#print axioms Bolza.WPNativeHarmonicPullback.normalized_covariance
#print Bolza.WPNativeHarmonicPullback.tensor_pullback_eq
#print axioms Bolza.WPNativeHarmonicPullback.tensor_pullback_eq
#print Bolza.WPNativeHarmonicPullback.actual_upstairs_holomorphic
#print axioms Bolza.WPNativeHarmonicPullback.actual_upstairs_holomorphic
#print Bolza.WPNativeHarmonicPullback.actual_disk_holomorphic
#print axioms Bolza.WPNativeHarmonicPullback.actual_disk_holomorphic
#print Bolza.WPNativeHarmonicPullback.actual_disk_square
#print axioms Bolza.WPNativeHarmonicPullback.actual_disk_square
#print Bolza.WPNativeHarmonicPullback.actual_cover_density
#print axioms Bolza.WPNativeHarmonicPullback.actual_cover_density
#print Bolza.WPNativeHarmonicPullback.actual_upstairs_phase
#print axioms Bolza.WPNativeHarmonicPullback.actual_upstairs_phase
#print Bolza.WPNativeHarmonicPullback.actual_upstairs_norm
#print axioms Bolza.WPNativeHarmonicPullback.actual_upstairs_norm
#print Bolza.WPNativeHarmonicPullback.actual_disk_phase
#print axioms Bolza.WPNativeHarmonicPullback.actual_disk_phase
#print Bolza.WPNativeHarmonicPullback.actual_disk_norm
#print axioms Bolza.WPNativeHarmonicPullback.actual_disk_norm
#print Bolza.WPNativeHarmonicPullback.actual_disk_center
#print axioms Bolza.WPNativeHarmonicPullback.actual_disk_center
#print Bolza.WPNativeHarmonicPullback.actual_deck_density
#print axioms Bolza.WPNativeHarmonicPullback.actual_deck_density
#print Bolza.WPNativeHarmonicPullback.actual_upstairs_covariance
#print axioms Bolza.WPNativeHarmonicPullback.actual_upstairs_covariance
#print Bolza.WPNativeHarmonicPullback.fieldTensor
#print axioms Bolza.WPNativeHarmonicPullback.fieldTensor
#print Bolza.WPNativeHarmonicPullback.fieldTensor_coefficients
#print axioms Bolza.WPNativeHarmonicPullback.fieldTensor_coefficients
#print Bolza.WPNativeHarmonicPullback.fieldTensor_recovery
#print axioms Bolza.WPNativeHarmonicPullback.fieldTensor_recovery
#print Bolza.WPNativeHarmonicPullback.fieldCoefficient
#print axioms Bolza.WPNativeHarmonicPullback.fieldCoefficient
#print Bolza.WPNativeHarmonicPullback.fieldCoefficient_phase
#print axioms Bolza.WPNativeHarmonicPullback.fieldCoefficient_phase
#print Bolza.WPNativeHarmonicPullback.fieldCoefficient_norm
#print axioms Bolza.WPNativeHarmonicPullback.fieldCoefficient_norm
#print Bolza.WPNativeHarmonicPullback.field_disk_center
#print axioms Bolza.WPNativeHarmonicPullback.field_disk_center
#print Bolza.WPNativeHarmonicPullback.fieldCoefficient_covariance
#print axioms Bolza.WPNativeHarmonicPullback.fieldCoefficient_covariance
