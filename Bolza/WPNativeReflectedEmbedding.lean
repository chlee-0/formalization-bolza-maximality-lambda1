/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeReflectedBanach
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
namespace Bolza.WPNativeReflectedEmbedding
open Complex Set Topology Filter Bundle MeasureTheory
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate ENNReal
open GluedCurve CurveAtlas LocalConformalFrame H0ComplexRegularBundle
open WPNativeReflectedHarmonic WPNativeReflectedDeckAction WPNativeCoverOrientation WPNativeReflectedBanach
attribute [local instance] lowerTopology
attribute [local instance] WPNativeBeltramiComplex.fieldAddCommGroup
attribute [local instance] WPNativeBeltramiComplex.complexModule
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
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
theorem weighted_value_norm (F : K) (v : Lower) : letI := HN;letI := HV;
    ‖((J F).val) v‖=(1/2:ℝ)*‖WPNativeLInfinityProjection.output C rho F (pr0 (mirrorUpper v))‖ := by
  letI := HN
  letI := HV
  rw [←WPNativeReflectedBanach.weight_recover (J F).val v,
    WPNativeReflectedBanach.inclusion_recover C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F v,
    WPNativeReflectedHarmonic.actual_weight_identity pr0 rho hr F v,
    WPNativeHarmonicPullback.fieldCoefficient_norm pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive F (mirrorUpper v)]

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem output_pointwise_bound (F : K) (p : Space) : letI := HN;letI := HV;
    ‖WPNativeLInfinityProjection.output C rho F p‖≤2*‖J F‖ := by
  letI := HN
  letI := HV
  obtain ⟨z,rfl⟩ := WPNativeComplexCover.actual_surjective Γ0 pr0 e0 ep0 p
  have he := weighted_value_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F (mirrorLower z)
  rw [upper_lower] at he
  have hv := ((J F).val).norm_coe_le_norm (mirrorLower z)
  change ‖((J F).val) (mirrorLower z)‖≤‖J F‖ at hv
  linarith

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem native_lower_bound (F : K) : letI := HN;letI := HV;
    ‖F‖≤(2*Real.sqrt ((μ0).real Set.univ))*‖J F‖ := by
  letI := HN
  letI := HV
  letI := LocalMaximalityWPNorm.native_finite g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  rw [WPNativeLInfinityRetraction.field_norm C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F]
  have h := LocalMaximalityWPNorm.wpNorm_le_area μ0
    (WPNativeLInfinityRetraction.output_measurable C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys F).aestronglyMeasurable
    (mul_nonneg (by norm_num : (0:ℝ)≤2) (norm_nonneg (J F)))
    (Filter.Eventually.of_forall (output_pointwise_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F))
  nlinarith only [h]

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem native_distance_lower_bound (F G : K) : letI := HN;letI := HV;
    dist F G≤(2*Real.sqrt ((μ0).real Set.univ))*dist (J F) (J G) := by
  letI := HN
  letI := HV
  simpa only [dist_eq_norm,map_sub] using native_lower_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive (F-G)

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_uniformEmbedding : letI := HN;letI := HV;IsUniformEmbedding J := by
  letI := HN
  letI := HV
  apply (J).isUniformEmbedding_of_bound
    («K»:=⟨2*Real.sqrt ((μ0).real Set.univ),mul_nonneg (by norm_num) (Real.sqrt_nonneg _)⟩)
  intro F
  exact native_lower_bound C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive F

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_injective : letI := HN;letI := HV;Function.Injective J := by
  letI := HN
  letI := HV
  exact (inclusion_uniformEmbedding C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive).injective

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_eq_iff (F G : K) : letI := HN;letI := HV;J F=J G ↔ F=G := by
  letI := HN
  letI := HV
  exact ⟨fun h=>(inclusion_injective C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive) h,congrArg J⟩

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_zero_iff (F : K) : letI := HN;letI := HV;J F=0 ↔ F=0 := by
  letI := HN
  letI := HV
  constructor
  · intro h
    apply inclusion_injective C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive
    simpa only [map_zero] using h
  · rintro rfl
    exact (J).map_zero

include hr hpos hm hbase ep0 sm0 hg0 ha0 hsys0 hsys hpositive in
theorem inclusion_isEmbedding : letI := HN;letI := HV;IsEmbedding J := by
  letI := HN
  letI := HV
  exact (inclusion_uniformEmbedding C rho hr hpos hm g0 hbase Γ0 h0 ha0 pr0 e0 ep0 sm0 hg0 sys hsys0 hsys zbase hpositive).isEmbedding
end NativeBound
end Bolza.WPNativeReflectedEmbedding

run_cmd do
  for n in [
      ``Bolza.WPNativeReflectedEmbedding.weighted_value_norm,
      ``Bolza.WPNativeReflectedEmbedding.output_pointwise_bound,
      ``Bolza.WPNativeReflectedEmbedding.native_lower_bound,
      ``Bolza.WPNativeReflectedEmbedding.native_distance_lower_bound,
      ``Bolza.WPNativeReflectedEmbedding.inclusion_uniformEmbedding,
      ``Bolza.WPNativeReflectedEmbedding.inclusion_injective,
      ``Bolza.WPNativeReflectedEmbedding.inclusion_eq_iff,
      ``Bolza.WPNativeReflectedEmbedding.inclusion_zero_iff,
      ``Bolza.WPNativeReflectedEmbedding.inclusion_isEmbedding] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeReflectedEmbedding.weighted_value_norm
#print axioms Bolza.WPNativeReflectedEmbedding.weighted_value_norm
#print Bolza.WPNativeReflectedEmbedding.output_pointwise_bound
#print axioms Bolza.WPNativeReflectedEmbedding.output_pointwise_bound
#print Bolza.WPNativeReflectedEmbedding.native_lower_bound
#print axioms Bolza.WPNativeReflectedEmbedding.native_lower_bound
#print Bolza.WPNativeReflectedEmbedding.native_distance_lower_bound
#print axioms Bolza.WPNativeReflectedEmbedding.native_distance_lower_bound
#print Bolza.WPNativeReflectedEmbedding.inclusion_uniformEmbedding
#print axioms Bolza.WPNativeReflectedEmbedding.inclusion_uniformEmbedding
#print Bolza.WPNativeReflectedEmbedding.inclusion_injective
#print axioms Bolza.WPNativeReflectedEmbedding.inclusion_injective
#print Bolza.WPNativeReflectedEmbedding.inclusion_eq_iff
#print axioms Bolza.WPNativeReflectedEmbedding.inclusion_eq_iff
#print Bolza.WPNativeReflectedEmbedding.inclusion_zero_iff
#print axioms Bolza.WPNativeReflectedEmbedding.inclusion_zero_iff
#print Bolza.WPNativeReflectedEmbedding.inclusion_isEmbedding
#print axioms Bolza.WPNativeReflectedEmbedding.inclusion_isEmbedding
