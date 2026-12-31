/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeQuadraticDescent
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
namespace Bolza.WPNativeHarmonicDescent
open Complex Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate ENNReal
open GluedCurve CurveAtlas LocalConformalFrame H0ComplexRegularBundle
open WPNativeCoverOrientation WPNativeQuadraticPullback WPNativeReflectedHarmonic
open WPNativeReflectedDeckAction WPNativeReflectedBanach WPNativeReflectedCoverCoefficient
open WPNativeHarmonicPullback WPNativeQuadraticDescent
attribute [local instance] lowerTopology
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

theorem coefficient_injective (Γ0 : Subgroup (ℍ≃ᵢℍ)) : Function.Injective (coefficient Γ0) := by
  intro G H he
  apply Subtype.ext
  apply DFunLike.ext
  intro v
  have hv := congrArg (fun f : BoundedContinuousFunction ℍ ℂ=>f (mirrorUpper v)) he
  simp only [coefficient_apply,lower_upper] at hv
  exact mul_left_cancel₀ (by norm_num : (-2:ℂ)≠0) hv

theorem tensor_regularField (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
    (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
    (s : RegularTensorSection) :
    fieldTensor rho hr (WPNativeLInfinityAnnihilator.regularField rho hr hpos s)=s := by
  simpa only [fieldTensor,WPNativeLInfinityAnnihilator.regularField_coefficients] using
    (WPHarmonicTensorAdmission.regular_roundtrip rho s hr hpos)

section Actual
variable (pr0 : ℍ→Space)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)
  (Γ0 : Subgroup (ℍ≃ᵢℍ)) (e0 : ThinPartEmbeddedCollar.Ambient Γ0≃ₜSpace)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)
  (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
  (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
  (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
  (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
    (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z w))
  (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)

include sm0 ep0 hr hpos hbase hg0 hpositive in
def admit (G : reflectedSpace Γ0) : WPNativeBeltramiComplex.fields rho :=
  WPNativeLInfinityAnnihilator.regularField rho hr hpos
    (descent pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem fieldTensor_admit (G : reflectedSpace Γ0) :
    fieldTensor rho hr (admit pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G)=descent pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive G :=
  tensor_regularField rho hr hpos _
end Actual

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

local notation "A" => admit pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem admit_inclusion (F : K) : letI := HN;letI := HV;A (J F)=F := by
  letI := HN
  letI := HV
  change WPNativeLInfinityAnnihilator.regularField rho hr hpos (descent pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive (J F))=F
  rw [native_descent_fieldTensor C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F]
  exact fieldTensor_recovery rho hr hpos F

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem coefficient_admit (G : reflectedSpace Γ0) (z : ℍ) : letI := HN;letI := HV;
    coefficient Γ0 (J (A G)) z=coefficient Γ0 G z := by
  letI := HN
  letI := HV
  have h := nativeCoefficient_recovery C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive (A G) z
  change coefficient Γ0 (J (A G)) z=fieldCoefficient rho hr pr0 (A G) z at h
  rw [h]
  unfold fieldCoefficient WPDiskHarmonicPullback.upstairsBeltrami
  rw [tensor_pullback_eq pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive,
    fieldTensor_admit pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive,descent_pullback pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive]
  exact (coefficient_quadratic Γ0 G z).symm

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_admit (G : reflectedSpace Γ0) : letI := HN;letI := HV;J (A G)=G := by
  letI := HN
  letI := HV
  apply coefficient_injective Γ0
  apply DFunLike.ext
  intro z
  exact coefficient_admit C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive G z

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_surjective : letI := HN;letI := HV;Function.Surjective J := by
  letI := HN
  letI := HV
  intro G
  exact ⟨A G,inclusion_admit C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive G⟩

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem admit_add (G H : reflectedSpace Γ0) : letI := HN;letI := HV;
    A (G+H)=A G+A H := by
  letI := HN
  letI := HV
  apply WPNativeReflectedEmbedding.inclusion_injective C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive
  simp only [map_add,inclusion_admit C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive]

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem admit_smul (c : ℂ) (G : reflectedSpace Γ0) : letI := HN;letI := HV;
    A (c • G)=c • A G := by
  letI := HN
  letI := HV
  apply WPNativeReflectedEmbedding.inclusion_injective C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive
  simp only [map_smul,RingHom.id_apply,inclusion_admit C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive]

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem admit_bound (G : reflectedSpace Γ0) : letI := HN;letI := HV;
    ‖A G‖≤(2*Real.sqrt ((μ0).real Set.univ))*‖G‖ := by
  letI := HN
  letI := HV
  have h := WPNativeReflectedEmbedding.native_lower_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive (A G)
  rw [inclusion_admit C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive G] at h
  exact h

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
def inverseLinear : letI := HN;letI := HV;reflectedSpace Γ0→ₗ[ℂ]K := by
  letI := HN
  letI := HV
  exact {toFun := A,map_add' := admit_add C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive,map_smul' := admit_smul C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive}

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
def inverse : letI := HN;letI := HV;reflectedSpace Γ0→L[ℂ]K := by
  letI := HN
  letI := HV
  exact (inverseLinear C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive).mkContinuous (2*Real.sqrt ((μ0).real Set.univ))
    (admit_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inverse_apply (G : reflectedSpace Γ0) : letI := HN;letI := HV;
    inverse C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive G=A G := rfl

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inverse_bound (G : reflectedSpace Γ0) : letI := HN;letI := HV;
    ‖inverse C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive G‖≤(2*Real.sqrt ((μ0).real Set.univ))*‖G‖ :=
  admit_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive G

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inverse_opNorm : letI := HN;letI := HV;
    ‖inverse C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive‖≤2*Real.sqrt ((μ0).real Set.univ) := by
  letI := HN
  letI := HV
  exact (inverse C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive).opNorm_le_bound
    (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (inverse_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
def equiv : letI := HN;letI := HV;K≃L[ℂ]reflectedSpace Γ0 := by
  letI := HN
  letI := HV
  exact
    { toLinearEquiv :=
        { (J).toLinearMap with
          invFun := A
          left_inv := admit_inclusion C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive
          right_inv := inclusion_admit C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive }
      continuous_toFun := (J).continuous
      continuous_invFun := (inverse C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive).continuous }

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem equiv_forward (F : K) : letI := HN;letI := HV;
    equiv C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F=J F := rfl

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem equiv_inverse (G : reflectedSpace Γ0) : letI := HN;letI := HV;
    (equiv C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive).symm G=A G := rfl

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inverse_comp_inclusion : letI := HN;letI := HV;
    (inverse C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive).comp J=ContinuousLinearMap.id ℂ K := by
  letI := HN
  letI := HV
  apply ContinuousLinearMap.ext
  intro F
  exact admit_inclusion C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_comp_inverse : letI := HN;letI := HV;
    (J).comp (inverse C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive)=ContinuousLinearMap.id ℂ (reflectedSpace Γ0) := by
  letI := HN
  letI := HV
  apply ContinuousLinearMap.ext
  intro G
  exact inclusion_admit C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive G

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_range : letI := HN;letI := HV;
    Set.range J=Set.univ := by
  letI := HN
  letI := HV
  exact Set.range_eq_univ.mpr (inclusion_surjective C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive)
end NativeBound
end Bolza.WPNativeHarmonicDescent

run_cmd do
  for n in [
      ``Bolza.WPNativeHarmonicDescent.coefficient_injective,
      ``Bolza.WPNativeHarmonicDescent.tensor_regularField,
      ``Bolza.WPNativeHarmonicDescent.admit,
      ``Bolza.WPNativeHarmonicDescent.fieldTensor_admit,
      ``Bolza.WPNativeHarmonicDescent.admit_inclusion,
      ``Bolza.WPNativeHarmonicDescent.coefficient_admit,
      ``Bolza.WPNativeHarmonicDescent.inclusion_admit,
      ``Bolza.WPNativeHarmonicDescent.inclusion_surjective,
      ``Bolza.WPNativeHarmonicDescent.admit_add,
      ``Bolza.WPNativeHarmonicDescent.admit_smul,
      ``Bolza.WPNativeHarmonicDescent.admit_bound,
      ``Bolza.WPNativeHarmonicDescent.inverseLinear,
      ``Bolza.WPNativeHarmonicDescent.inverse,
      ``Bolza.WPNativeHarmonicDescent.inverse_apply,
      ``Bolza.WPNativeHarmonicDescent.inverse_bound,
      ``Bolza.WPNativeHarmonicDescent.inverse_opNorm,
      ``Bolza.WPNativeHarmonicDescent.equiv,
      ``Bolza.WPNativeHarmonicDescent.equiv_forward,
      ``Bolza.WPNativeHarmonicDescent.equiv_inverse,
      ``Bolza.WPNativeHarmonicDescent.inverse_comp_inclusion,
      ``Bolza.WPNativeHarmonicDescent.inclusion_comp_inverse,
      ``Bolza.WPNativeHarmonicDescent.inclusion_range] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeHarmonicDescent.coefficient_injective
#print axioms Bolza.WPNativeHarmonicDescent.coefficient_injective
#print Bolza.WPNativeHarmonicDescent.tensor_regularField
#print axioms Bolza.WPNativeHarmonicDescent.tensor_regularField
#print Bolza.WPNativeHarmonicDescent.admit
#print axioms Bolza.WPNativeHarmonicDescent.admit
#print Bolza.WPNativeHarmonicDescent.fieldTensor_admit
#print axioms Bolza.WPNativeHarmonicDescent.fieldTensor_admit
#print Bolza.WPNativeHarmonicDescent.admit_inclusion
#print axioms Bolza.WPNativeHarmonicDescent.admit_inclusion
#print Bolza.WPNativeHarmonicDescent.coefficient_admit
#print axioms Bolza.WPNativeHarmonicDescent.coefficient_admit
#print Bolza.WPNativeHarmonicDescent.inclusion_admit
#print axioms Bolza.WPNativeHarmonicDescent.inclusion_admit
#print Bolza.WPNativeHarmonicDescent.inclusion_surjective
#print axioms Bolza.WPNativeHarmonicDescent.inclusion_surjective
#print Bolza.WPNativeHarmonicDescent.admit_add
#print axioms Bolza.WPNativeHarmonicDescent.admit_add
#print Bolza.WPNativeHarmonicDescent.admit_smul
#print axioms Bolza.WPNativeHarmonicDescent.admit_smul
#print Bolza.WPNativeHarmonicDescent.admit_bound
#print axioms Bolza.WPNativeHarmonicDescent.admit_bound
#print Bolza.WPNativeHarmonicDescent.inverseLinear
#print axioms Bolza.WPNativeHarmonicDescent.inverseLinear
#print Bolza.WPNativeHarmonicDescent.inverse
#print axioms Bolza.WPNativeHarmonicDescent.inverse
#print Bolza.WPNativeHarmonicDescent.inverse_apply
#print axioms Bolza.WPNativeHarmonicDescent.inverse_apply
#print Bolza.WPNativeHarmonicDescent.inverse_bound
#print axioms Bolza.WPNativeHarmonicDescent.inverse_bound
#print Bolza.WPNativeHarmonicDescent.inverse_opNorm
#print axioms Bolza.WPNativeHarmonicDescent.inverse_opNorm
#print Bolza.WPNativeHarmonicDescent.equiv
#print axioms Bolza.WPNativeHarmonicDescent.equiv
#print Bolza.WPNativeHarmonicDescent.equiv_forward
#print axioms Bolza.WPNativeHarmonicDescent.equiv_forward
#print Bolza.WPNativeHarmonicDescent.equiv_inverse
#print axioms Bolza.WPNativeHarmonicDescent.equiv_inverse
#print Bolza.WPNativeHarmonicDescent.inverse_comp_inclusion
#print axioms Bolza.WPNativeHarmonicDescent.inverse_comp_inclusion
#print Bolza.WPNativeHarmonicDescent.inclusion_comp_inverse
#print axioms Bolza.WPNativeHarmonicDescent.inclusion_comp_inverse
#print Bolza.WPNativeHarmonicDescent.inclusion_range
#print axioms Bolza.WPNativeHarmonicDescent.inclusion_range
