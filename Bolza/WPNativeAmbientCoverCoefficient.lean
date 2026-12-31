/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeHarmonicDescent
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.WPNativeAmbientCoverCoefficient
open Complex Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate ENNReal
open GluedCurve CurveAtlas LocalConformalFrame
open WPNativeCoverDifferential WPNativeCoverOrientation WPNativeQuadraticPullback
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

theorem scalar_agree (u v a b m : ℂ) (ha : a≠0) (hm : m≠0)
    (hu : v*conj m=u*m) (hb : b=m*a) :
    u*(conj a/a)=v*(conj b/b) := by
  rw [hb,map_mul,←mul_div_assoc,←mul_div_assoc]
  apply (div_eq_div_iff ha (mul_ne_zero hm ha)).2
  calc
    u*conj a*(m*a)=(u*m)*conj a*a := by ring
    _=(v*conj m)*conj a*a := by rw [hu]
    _=v*(conj m*conj a)*a := by ring

theorem scalar_norm (u d : ℂ) (hd : d≠0) : ‖u*(conj d/d)‖=‖u‖ := by
  rw [norm_mul,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hd),mul_one]

theorem scalar_covariance (u b a : ℂ) (hb : b≠0) (ha : a≠0) :
    (u*(conj b/b))*conj a/a=u*(conj (b*a)/(b*a)) := by
  rw [map_mul]
  field_simp

theorem scalar_intertwine (u d w : ℂ) (hd : d≠0) :
    d*((u*(conj d/d))*conj w)=u*conj (d*w) := by
  rw [map_mul]
  field_simp

def localValue (pr0 : ℍ→Space) (mu : WPHarmonicNorm.LocalFamily)
    (i : Bool) (k : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source) : ℂ :=
  mu i k ⟨pr0 z,hp⟩*(conj (coordinateDifferential pr0 i k z hp 1)/
    coordinateDifferential pr0 i k z hp 1)

/-- Point definition only; chart independence is derived below. -/
def pullCoefficient (pr0 : ℍ→Space) (mu : WPHarmonicNorm.LocalFamily) (z : ℍ) : ℂ :=
  localValue pr0 mu (chosenSide (pr0 z)) (chosenKind (pr0 z)) z (chosen_source (pr0 z))

/-- Uses the actual independent field's coefficient dictionary. -/
def fieldPullback (pr0 : ℍ→Space) (F : WPNativeBeltramiField.Field) : ℍ→ℂ :=
  pullCoefficient pr0 (WPNativeBeltramiField.coefficients F)

/-- ALL scalar functions, through the actual independent AntiI reconstruction. -/
def scalarPullback (pr0 : ℍ→Space) (C : MeasurableFrame.Cover) (f : Space→ℂ) : ℍ→ℂ :=
  fieldPullback pr0 (WPNativeAmbientL2.fromFunction C f)

theorem pull_add (pr0 : ℍ→Space) (mu nu : WPHarmonicNorm.LocalFamily) (z : ℍ) :
    pullCoefficient pr0 (mu+nu) z=pullCoefficient pr0 mu z+pullCoefficient pr0 nu z := by
  simp only [pullCoefficient,localValue,Pi.add_apply,add_mul]

theorem pull_smul (pr0 : ℍ→Space) (a : ℂ) (mu : WPHarmonicNorm.LocalFamily) (z : ℍ) :
    pullCoefficient pr0 (a • mu) z=a*pullCoefficient pr0 mu z := by
  simp only [pullCoefficient,localValue,Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem pull_zero (pr0 : ℍ→Space) (z : ℍ) :
    pullCoefficient pr0 (0:WPHarmonicNorm.LocalFamily) z=0 := by
  simp only [pullCoefficient,localValue,Pi.zero_apply,zero_mul]

section Actual
variable (pr0 : ℍ→Space) (C : MeasurableFrame.Cover)
  (rho : ∀ i k,FrameRegularity.Patch i k→ℝ) (hr : FrameChange.Compatible rho)
  (hpos : ∀ i k p,0<rho i k p)
  (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
  (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
    (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z w))

include hr hpos hbase hg0 in
theorem localValue_agree (mu : WPHarmonicNorm.LocalFamily) (hmu : BeltramiEnergy.Compatible mu)
    (i j : Bool) (k l : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source)
    (hq : pr0 z∈(chart j l).source) :
    localValue pr0 mu i k z hp=localValue pr0 mu j l z hq := by
  have hm := FrameChange.multiplier_ne_zero i j k l (pr0 z) hp hq
  have hc : mu j l ⟨pr0 z,hq⟩*conj (FrameChange.multiplier i j k l (pr0 z))=
      mu i k ⟨pr0 z,hp⟩*FrameChange.multiplier i j k l (pr0 z) := by
    rw [hmu i j k l (pr0 z) hp hq,mul_assoc]
    exact congrArg (fun v : ℂ=>mu i k ⟨pr0 z,hp⟩*v)
      (BeltramiTensor.phase_multiplier (FrameChange.multiplier i j k l (pr0 z)) hm)
  exact scalar_agree _ _ _ _ _
    (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp) hm hc
    (coordinate_change pr0 i j k l z hp hq 1)

include hr hpos hbase hg0 in
theorem pull_in_chart (mu : WPHarmonicNorm.LocalFamily) (hmu : BeltramiEnergy.Compatible mu)
    (i : Bool) (k : Kind) (z : ℍ) (hp : pr0 z∈(chart i k).source) :
    pullCoefficient pr0 mu z=localValue pr0 mu i k z hp :=
  localValue_agree pr0 C rho hr hpos g0 hbase hg0 mu hmu
    (chosenSide (pr0 z)) i (chosenKind (pr0 z)) k z (chosen_source (pr0 z)) hp

include hr hpos hbase hg0 in
theorem pull_norm (mu : WPHarmonicNorm.LocalFamily) (hmu : BeltramiEnergy.Compatible mu) (z : ℍ) :
    ‖pullCoefficient pr0 mu z‖=‖BeltramiEnergy.selected C mu (pr0 z)‖ := by
  rw [pullCoefficient,localValue,scalar_norm _ _
    (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 (chosen_source (pr0 z)))]
  exact (BeltramiEnergy.selected_norm_in_chart C mu hmu
    (chosenSide (pr0 z)) (chosenKind (pr0 z)) (pr0 z) (chosen_source (pr0 z))).symm

include hr hpos hbase hg0 in
theorem field_norm (F : WPNativeBeltramiField.Field) (hF : WPNativeBeltramiField.AntiI F) (z : ℍ) :
    ‖fieldPullback pr0 F z‖=WPNativeBeltramiField.pointNorm F g0 (pr0 z) := by
  rw [fieldPullback,pull_norm pr0 C rho hr hpos g0 hbase hg0 _
    (WPNativeBeltramiField.compatible F hF)]
  exact (WPNativeBeltramiField.pointNorm_eq F hF C rho hr g0 hbase (pr0 z)).symm

include hr hpos hbase hg0 in
theorem scalar_norm_at (f : Space→ℂ) (z : ℍ) :
    ‖scalarPullback pr0 C f z‖=‖f (pr0 z)‖ := by
  unfold scalarPullback fieldPullback
  rw [WPNativeAmbientL2.coefficients_fromFunction]
  simpa only [WPNativeAmbientL2.selected_family] using
    (pull_norm pr0 C rho hr hpos g0 hbase hg0 (WPNativeAmbientL2.family C f)
      (WPNativeAmbientL2.family_compatible C f) z)

variable (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)
  (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)

include sm0 hr hpos hbase hg0 hpositive in
theorem field_tangent_intertwining (F : WPNativeBeltramiField.Field)
    (hF : WPNativeBeltramiField.AntiI F) (z : ℍ) (w : ℂ) :
    mfderiv Ir Ir pr0 z ((ThinPartFermiCovering.complexTangent z).symm
      (fieldPullback pr0 F z*conj w))=
      F (pr0 z) (mfderiv Ir Ir pr0 z ((ThinPartFermiCovering.complexTangent z).symm w)) := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  apply (coordinates i k (pr0 z) hp).injective
  rw [WPNativeBeltramiField.reconstruction F hF i k (pr0 z) hp]
  change coordinateDifferential pr0 i k z hp (fieldPullback pr0 F z*conj w)=
    WPNativeBeltramiField.coefficients F i k ⟨pr0 z,hp⟩*conj (coordinateDifferential pr0 i k z hp w)
  rw [actual_positive_whole pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp
      (fieldPullback pr0 F z*conj w),
    actual_positive_whole pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp w,
    fieldPullback,pull_in_chart pr0 C rho hr hpos g0 hbase hg0 _
      (WPNativeBeltramiField.compatible F hF) i k z hp]
  exact scalar_intertwine _ _ _ (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp)

include sm0 hr hpos hbase hg0 hpositive in
theorem field_pullback_unique (F : WPNativeBeltramiField.Field)
    (hF : WPNativeBeltramiField.AntiI F) (z : ℍ) (u : ℂ)
    (hu : ∀ w : ℂ,mfderiv Ir Ir pr0 z ((ThinPartFermiCovering.complexTangent z).symm (u*conj w))=
      F (pr0 z) (mfderiv Ir Ir pr0 z ((ThinPartFermiCovering.complexTangent z).symm w))) :
    u=fieldPullback pr0 F z := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  have h := (hu 1).trans (field_tangent_intertwining pr0 C rho hr hpos g0 hbase hg0
    sm0 zbase hpositive F hF z 1).symm
  have hc := congrArg (coordinates i k (pr0 z) hp) h
  change coordinateDifferential pr0 i k z hp (u*conj 1)=
    coordinateDifferential pr0 i k z hp (fieldPullback pr0 F z*conj 1) at hc
  simp only [map_one,mul_one] at hc
  rw [actual_positive_whole pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp u,
    actual_positive_whole pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive i k z hp
      (fieldPullback pr0 F z)] at hc
  exact mul_left_cancel₀ (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hp) hc

include sm0 hr hpos hbase hg0 hpositive in
theorem harmonic_recovery (F : WPNativeBeltramiComplex.fields rho) (z : ℍ) :
    fieldPullback pr0 F.val z=WPNativeHarmonicPullback.fieldCoefficient rho hr pr0 F z := by
  exact (WPNativeHarmonicPullback.fieldCoefficient_phase pr0 sm0 C rho hr hpos g0 hbase hg0
    zbase hpositive F (chosenSide (pr0 z)) (chosenKind (pr0 z)) z (chosen_source (pr0 z))).symm

variable (Γ0 : Subgroup (ℍ≃ᵢℍ)) (e0 : ThinPartEmbeddedCollar.Ambient Γ0≃ₜSpace)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem pull_covariance (mu : WPHarmonicNorm.LocalFamily) (hmu : BeltramiEnergy.Compatible mu)
    (g : Γ0) (z : ℍ) :
    pullCoefficient pr0 mu ((g : ℍ≃ᵢℍ) z)*conj (deckDerivative (g : ℍ≃ᵢℍ) z)/
      deckDerivative (g : ℍ≃ᵢℍ) z=pullCoefficient pr0 mu z := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  have hg := WPNativeComplexCover.actual_deck_invariant Γ0 pr0 e0 ep0 g z
  have hpg : pr0 ((g : ℍ≃ᵢℍ) z)∈(chart i k).source := by rw [hg];exact hp
  have hm : mu i k ⟨pr0 ((g : ℍ≃ᵢℍ) z),hpg⟩=mu i k ⟨pr0 z,hp⟩ :=
    congrArg (mu i k) (Subtype.ext hg)
  rw [pull_in_chart pr0 C rho hr hpos g0 hbase hg0 mu hmu i k _ hpg,
    pull_in_chart pr0 C rho hr hpos g0 hbase hg0 mu hmu i k z hp]
  unfold localValue
  rw [hm]
  rw [scalar_covariance _ _ _ (actual_first_nonzero pr0 C rho hr hpos g0 hbase hg0 hpg)
    (actual_deck_derivative_ne_zero pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g z),
    actual_derivative_chain pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g i k z hp hpg]

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem field_covariance (F : WPNativeBeltramiField.Field) (hF : WPNativeBeltramiField.AntiI F)
    (g : Γ0) (z : ℍ) :
    fieldPullback pr0 F ((g : ℍ≃ᵢℍ) z)*conj (deckDerivative (g : ℍ≃ᵢℍ) z)/
      deckDerivative (g : ℍ≃ᵢℍ) z=fieldPullback pr0 F z :=
  pull_covariance pr0 C rho hr hpos g0 hbase hg0 sm0 zbase hpositive Γ0 e0 ep0
    (WPNativeBeltramiField.coefficients F) (WPNativeBeltramiField.compatible F hF) g z

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem scalar_covariance_at (f : Space→ℂ) (g : Γ0) (z : ℍ) :
    scalarPullback pr0 C f ((g : ℍ≃ᵢℍ) z)*conj (deckDerivative (g : ℍ≃ᵢℍ) z)/
      deckDerivative (g : ℍ≃ᵢℍ) z=scalarPullback pr0 C f z :=
  field_covariance pr0 C rho hr hpos g0 hbase hg0 sm0 zbase hpositive Γ0 e0 ep0
    (WPNativeAmbientL2.fromFunction C f) (WPNativeAmbientL2.fromFunction_antiI C f) g z
end Actual
end Bolza.WPNativeAmbientCoverCoefficient

run_cmd do
  for n in [
      ``Bolza.WPNativeAmbientCoverCoefficient.scalar_agree,
      ``Bolza.WPNativeAmbientCoverCoefficient.scalar_norm,
      ``Bolza.WPNativeAmbientCoverCoefficient.scalar_covariance,
      ``Bolza.WPNativeAmbientCoverCoefficient.scalar_intertwine,
      ``Bolza.WPNativeAmbientCoverCoefficient.localValue,
      ``Bolza.WPNativeAmbientCoverCoefficient.pullCoefficient,
      ``Bolza.WPNativeAmbientCoverCoefficient.fieldPullback,
      ``Bolza.WPNativeAmbientCoverCoefficient.scalarPullback,
      ``Bolza.WPNativeAmbientCoverCoefficient.pull_add,
      ``Bolza.WPNativeAmbientCoverCoefficient.pull_smul,
      ``Bolza.WPNativeAmbientCoverCoefficient.pull_zero,
      ``Bolza.WPNativeAmbientCoverCoefficient.localValue_agree,
      ``Bolza.WPNativeAmbientCoverCoefficient.pull_in_chart,
      ``Bolza.WPNativeAmbientCoverCoefficient.pull_norm,
      ``Bolza.WPNativeAmbientCoverCoefficient.field_norm,
      ``Bolza.WPNativeAmbientCoverCoefficient.scalar_norm_at,
      ``Bolza.WPNativeAmbientCoverCoefficient.field_tangent_intertwining,
      ``Bolza.WPNativeAmbientCoverCoefficient.field_pullback_unique,
      ``Bolza.WPNativeAmbientCoverCoefficient.harmonic_recovery,
      ``Bolza.WPNativeAmbientCoverCoefficient.pull_covariance,
      ``Bolza.WPNativeAmbientCoverCoefficient.field_covariance,
      ``Bolza.WPNativeAmbientCoverCoefficient.scalar_covariance_at] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeAmbientCoverCoefficient.scalar_agree
#print axioms Bolza.WPNativeAmbientCoverCoefficient.scalar_agree
#print Bolza.WPNativeAmbientCoverCoefficient.scalar_norm
#print axioms Bolza.WPNativeAmbientCoverCoefficient.scalar_norm
#print Bolza.WPNativeAmbientCoverCoefficient.scalar_covariance
#print axioms Bolza.WPNativeAmbientCoverCoefficient.scalar_covariance
#print Bolza.WPNativeAmbientCoverCoefficient.scalar_intertwine
#print axioms Bolza.WPNativeAmbientCoverCoefficient.scalar_intertwine
#print Bolza.WPNativeAmbientCoverCoefficient.localValue
#print axioms Bolza.WPNativeAmbientCoverCoefficient.localValue
#print Bolza.WPNativeAmbientCoverCoefficient.pullCoefficient
#print axioms Bolza.WPNativeAmbientCoverCoefficient.pullCoefficient
#print Bolza.WPNativeAmbientCoverCoefficient.fieldPullback
#print axioms Bolza.WPNativeAmbientCoverCoefficient.fieldPullback
#print Bolza.WPNativeAmbientCoverCoefficient.scalarPullback
#print axioms Bolza.WPNativeAmbientCoverCoefficient.scalarPullback
#print Bolza.WPNativeAmbientCoverCoefficient.pull_add
#print axioms Bolza.WPNativeAmbientCoverCoefficient.pull_add
#print Bolza.WPNativeAmbientCoverCoefficient.pull_smul
#print axioms Bolza.WPNativeAmbientCoverCoefficient.pull_smul
#print Bolza.WPNativeAmbientCoverCoefficient.pull_zero
#print axioms Bolza.WPNativeAmbientCoverCoefficient.pull_zero
#print Bolza.WPNativeAmbientCoverCoefficient.localValue_agree
#print axioms Bolza.WPNativeAmbientCoverCoefficient.localValue_agree
#print Bolza.WPNativeAmbientCoverCoefficient.pull_in_chart
#print axioms Bolza.WPNativeAmbientCoverCoefficient.pull_in_chart
#print Bolza.WPNativeAmbientCoverCoefficient.pull_norm
#print axioms Bolza.WPNativeAmbientCoverCoefficient.pull_norm
#print Bolza.WPNativeAmbientCoverCoefficient.field_norm
#print axioms Bolza.WPNativeAmbientCoverCoefficient.field_norm
#print Bolza.WPNativeAmbientCoverCoefficient.scalar_norm_at
#print axioms Bolza.WPNativeAmbientCoverCoefficient.scalar_norm_at
#print Bolza.WPNativeAmbientCoverCoefficient.field_tangent_intertwining
#print axioms Bolza.WPNativeAmbientCoverCoefficient.field_tangent_intertwining
#print Bolza.WPNativeAmbientCoverCoefficient.field_pullback_unique
#print axioms Bolza.WPNativeAmbientCoverCoefficient.field_pullback_unique
#print Bolza.WPNativeAmbientCoverCoefficient.harmonic_recovery
#print axioms Bolza.WPNativeAmbientCoverCoefficient.harmonic_recovery
#print Bolza.WPNativeAmbientCoverCoefficient.pull_covariance
#print axioms Bolza.WPNativeAmbientCoverCoefficient.pull_covariance
#print Bolza.WPNativeAmbientCoverCoefficient.field_covariance
#print axioms Bolza.WPNativeAmbientCoverCoefficient.field_covariance
#print Bolza.WPNativeAmbientCoverCoefficient.scalar_covariance_at
#print axioms Bolza.WPNativeAmbientCoverCoefficient.scalar_covariance_at
