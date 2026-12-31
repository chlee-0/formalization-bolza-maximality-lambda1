/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeAmbientCoverCoefficient
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Bolza.WPNativeCoverMeasureTransport
open Set MeasureTheory Filter Topology Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal
open GluedCurve CurveAtlas ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)

theorem null_glue {X I : Type*} [MeasurableSpace X] (μ : Measure X)
    (U : I→Set X) (S : Set I) (hS : S.Countable) (hcover : (⋃ i∈S,U i)=univ)
    (N : Set X) (hnull : ∀ i∈S,(μ.restrict (U i)) N=0) : μ N=0 := by
  have he : N=⋃ i∈S,N∩U i := by rw [← inter_iUnion₂,hcover,inter_univ]
  rw [he,measure_biUnion_null_iff hS]
  exact fun i hi=>Measure.measure_inter_eq_zero_of_restrict (hnull i hi)

theorem qmp_of_null {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X→Y) (ν : Measure X) (μ : Measure Y) (hf : Measurable f)
    (hn : ∀ N : Set Y,μ N=0→ν (f ⁻¹' N)=0) : QuasiMeasurePreserving f ν μ := by
  refine ⟨hf.aemeasurable,Measure.AbsolutelyContinuous.mk (fun N hN hz=>?_)⟩
  rw [Measure.map_apply hf hN]
  exact hn N hz

theorem countable_open_cover {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (U : X→Set X) (ho : ∀ x,IsOpen (U x)) (hm : ∀ x,x∈U x) :
    ∃ S : Set X,S.Countable ∧ (⋃ x∈S,U x)=univ := by
  have hc : univ⊆⋃ x,U x := by
    intro x hx
    exact mem_iUnion.mpr ⟨x,hm x⟩
  obtain ⟨S,hS,hs⟩ := isLindelof_univ.elim_countable_subcover U ho hc
  exact ⟨S,hS,eq_univ_of_forall (fun x=>hs (mem_univ x))⟩


variable (Γ0 : Subgroup (ℍ≃ᵢℍ)) (h0 : LocalDisjoint Γ0)

def upperPatch (z : ℍ) : Set ℍ := (branch Γ0 h0 z).target

def sourcePatch (e0 : Ambient Γ0≃ₜSpace) (z : ℍ) : Set Space :=
  e0.symm ⁻¹' (branch Γ0 h0 z).source

theorem upperPatch_open (z : ℍ) : IsOpen (upperPatch Γ0 h0 z) :=
  (branch Γ0 h0 z).open_target

theorem sourcePatch_open (e0 : Ambient Γ0≃ₜSpace) (z : ℍ) :
    IsOpen (sourcePatch Γ0 h0 e0 z) :=
  (branch Γ0 h0 z).open_source.preimage e0.symm.continuous

theorem sourcePatch_preimage (e0 : Ambient Γ0≃ₜSpace) (z : ℍ) :
    e0 ⁻¹' sourcePatch Γ0 h0 e0 z=(branch Γ0 h0 z).source := by
  ext q
  simp only [sourcePatch,mem_preimage,e0.symm_apply_apply]

theorem upperPatch_center (z : ℍ) : z∈upperPatch Γ0 h0 z := by
  have ht := (branch Γ0 h0 z).map_source (branch_source Γ0 h0 z)
  simpa only [upperPatch,branch_center] using ht

theorem countable_upperPatches :
    ∃ S : Set ℍ,S.Countable ∧ (⋃ z∈S,upperPatch Γ0 h0 z)=univ :=
  countable_open_cover (upperPatch Γ0 h0) (upperPatch_open Γ0 h0) (upperPatch_center Γ0 h0)

variable (pr0 : ℍ→Space) (e0 : Ambient Γ0≃ₜSpace)
    (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)

include ep0 in
theorem pr_continuous : Continuous pr0 := by
  have he : pr0=e0∘ambientProjection Γ0 := (funext ep0).symm
  rw [he]
  exact e0.continuous.comp (ambientProjection_continuous Γ0)

include ep0 in
theorem pr_measurable : Measurable pr0 :=
  (pr_continuous Γ0 pr0 e0 ep0).measurable

variable (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
    (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph Ir P ω pr0)
    (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
      (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
local notation "μ0" => LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0

include ep0 sm0 hg0 in
theorem source_measure_preserving :
    MeasurePreserving e0 (ThinPartAmbientVolume.metricVolume Γ0 h0) μ0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC:=g0)
  exact ThinPartSourceVolume.measurePreserving Γ0 h0 pr0 e0 ep0 sm0
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)

include ep0 sm0 hg0 in
theorem restricted_measure_preserving (z : ℍ) :
    MeasurePreserving pr0 (volume.restrict (upperPatch Γ0 h0 z))
      ((μ0).restrict (sourcePatch Γ0 h0 e0 z)) := by
  have he := (source_measure_preserving Γ0 h0 pr0 e0 ep0 g0 sm0 hg0).restrict_preimage
    (sourcePatch_open Γ0 h0 e0 z).measurableSet
  rw [sourcePatch_preimage] at he
  have hp := ThinPartAmbientVolume.projection_branch_measurePreserving Γ0 h0
    (ThinPartIsometryAnalytic.groups_analytic Γ0) z
  have h := he.comp hp
  have hf : e0∘ambientProjection Γ0=pr0 := funext ep0
  rw [hf] at h
  exact h

include ep0 sm0 hg0 in
theorem restricted_map_eq (z : ℍ) :
    Measure.map pr0 (volume.restrict (upperPatch Γ0 h0 z))=
      (μ0).restrict (sourcePatch Γ0 h0 e0 z) :=
  (restricted_measure_preserving Γ0 h0 pr0 e0 ep0 g0 sm0 hg0 z).map_eq

include ep0 sm0 hg0 in
theorem restricted_preimage_null (z : ℍ) (N : Set Space) (hN : μ0 N=0) :
    (volume.restrict (upperPatch Γ0 h0 z)) (pr0 ⁻¹' N)=0 := by
  have hn : (μ0).restrict (sourcePatch Γ0 h0 e0 z) N=0 := by
    apply le_antisymm _ zero_le
    exact (Measure.restrict_apply_le _ _).trans_eq hN
  exact (restricted_measure_preserving Γ0 h0 pr0 e0 ep0 g0 sm0 hg0 z).preimage_null hn

include ep0 sm0 hg0 in
theorem preimage_null (N : Set Space) (hN : μ0 N=0) :
    (volume : Measure ℍ) (pr0 ⁻¹' N)=0 := by
  obtain ⟨S,hS,hcover⟩ := countable_upperPatches Γ0 h0
  exact null_glue volume (upperPatch Γ0 h0) S hS hcover (pr0 ⁻¹' N)
    (fun z hz=>restricted_preimage_null Γ0 h0 pr0 e0 ep0 g0 sm0 hg0 z N hN)

include ep0 sm0 hg0 in
theorem quasi_measure_preserving : QuasiMeasurePreserving pr0 volume μ0 :=
  qmp_of_null pr0 volume μ0 (pr_measurable Γ0 pr0 e0 ep0)
    (preimage_null Γ0 h0 pr0 e0 ep0 g0 sm0 hg0)

include ep0 sm0 hg0 in
theorem ae_pullback (Q : Space→Prop) (hQ : ∀ᵐ p∂μ0,Q p) :
    ∀ᵐ z∂(volume : Measure ℍ),Q (pr0 z) :=
  (quasi_measure_preserving Γ0 h0 pr0 e0 ep0 g0 sm0 hg0).ae hQ

include ep0 sm0 hg0 in
theorem ae_eq_pullback {E : Type*} (f g : Space→E) (hfg : f=ᵐ[μ0]g) :
    f∘pr0=ᵐ[(volume : Measure ℍ)]g∘pr0 :=
  (quasi_measure_preserving Γ0 h0 pr0 e0 ep0 g0 sm0 hg0).ae_eq_comp hfg

include ep0 sm0 hg0 in
theorem aemeasurable_pullback {E : Type*} [MeasurableSpace E] (f : Space→E)
    (hf : AEMeasurable f μ0) : AEMeasurable (f∘pr0) (volume : Measure ℍ) :=
  hf.comp_quasiMeasurePreserving (quasi_measure_preserving Γ0 h0 pr0 e0 ep0 g0 sm0 hg0)

include ep0 sm0 hg0 in
theorem aestronglyMeasurable_pullback (f : Space→ℂ) (hf : AEStronglyMeasurable f μ0) :
    AEStronglyMeasurable (f∘pr0) (volume : Measure ℍ) :=
  hf.comp_quasiMeasurePreserving (quasi_measure_preserving Γ0 h0 pr0 e0 ep0 g0 sm0 hg0)

include ep0 sm0 hg0 in
theorem ae_norm_bound (f : Space→ℂ) (B : ℝ) (hf : ∀ᵐ p∂μ0,‖f p‖≤B) :
    ∀ᵐ z∂(volume : Measure ℍ),‖f (pr0 z)‖≤B :=
  ae_pullback Γ0 h0 pr0 e0 ep0 g0 sm0 hg0 (fun p=>‖f p‖≤B) hf

include ep0 sm0 hg0 in
theorem same_native_volume : μ0=LocalMaximalityCurveModelVolume.realAtlasVolume g0 :=
  LocalMaximalityCurveDensityTransport.sourceVolume_eq_native g0 Γ0 h0 pr0 e0 ep0 sm0 hg0

end Bolza.WPNativeCoverMeasureTransport

run_cmd do
  for n in [
      ``Bolza.WPNativeCoverMeasureTransport.null_glue,
      ``Bolza.WPNativeCoverMeasureTransport.qmp_of_null,
      ``Bolza.WPNativeCoverMeasureTransport.countable_open_cover,
      ``Bolza.WPNativeCoverMeasureTransport.upperPatch,
      ``Bolza.WPNativeCoverMeasureTransport.sourcePatch,
      ``Bolza.WPNativeCoverMeasureTransport.upperPatch_open,
      ``Bolza.WPNativeCoverMeasureTransport.sourcePatch_open,
      ``Bolza.WPNativeCoverMeasureTransport.sourcePatch_preimage,
      ``Bolza.WPNativeCoverMeasureTransport.upperPatch_center,
      ``Bolza.WPNativeCoverMeasureTransport.countable_upperPatches,
      ``Bolza.WPNativeCoverMeasureTransport.pr_continuous,
      ``Bolza.WPNativeCoverMeasureTransport.pr_measurable,
      ``Bolza.WPNativeCoverMeasureTransport.source_measure_preserving,
      ``Bolza.WPNativeCoverMeasureTransport.restricted_measure_preserving,
      ``Bolza.WPNativeCoverMeasureTransport.restricted_map_eq,
      ``Bolza.WPNativeCoverMeasureTransport.restricted_preimage_null,
      ``Bolza.WPNativeCoverMeasureTransport.preimage_null,
      ``Bolza.WPNativeCoverMeasureTransport.quasi_measure_preserving,
      ``Bolza.WPNativeCoverMeasureTransport.ae_pullback,
      ``Bolza.WPNativeCoverMeasureTransport.ae_eq_pullback,
      ``Bolza.WPNativeCoverMeasureTransport.aemeasurable_pullback,
      ``Bolza.WPNativeCoverMeasureTransport.aestronglyMeasurable_pullback,
      ``Bolza.WPNativeCoverMeasureTransport.ae_norm_bound,
      ``Bolza.WPNativeCoverMeasureTransport.same_native_volume] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeCoverMeasureTransport.null_glue
#print axioms Bolza.WPNativeCoverMeasureTransport.null_glue
#print Bolza.WPNativeCoverMeasureTransport.qmp_of_null
#print axioms Bolza.WPNativeCoverMeasureTransport.qmp_of_null
#print Bolza.WPNativeCoverMeasureTransport.countable_open_cover
#print axioms Bolza.WPNativeCoverMeasureTransport.countable_open_cover
#print Bolza.WPNativeCoverMeasureTransport.upperPatch
#print axioms Bolza.WPNativeCoverMeasureTransport.upperPatch
#print Bolza.WPNativeCoverMeasureTransport.sourcePatch
#print axioms Bolza.WPNativeCoverMeasureTransport.sourcePatch
#print Bolza.WPNativeCoverMeasureTransport.upperPatch_open
#print axioms Bolza.WPNativeCoverMeasureTransport.upperPatch_open
#print Bolza.WPNativeCoverMeasureTransport.sourcePatch_open
#print axioms Bolza.WPNativeCoverMeasureTransport.sourcePatch_open
#print Bolza.WPNativeCoverMeasureTransport.sourcePatch_preimage
#print axioms Bolza.WPNativeCoverMeasureTransport.sourcePatch_preimage
#print Bolza.WPNativeCoverMeasureTransport.upperPatch_center
#print axioms Bolza.WPNativeCoverMeasureTransport.upperPatch_center
#print Bolza.WPNativeCoverMeasureTransport.countable_upperPatches
#print axioms Bolza.WPNativeCoverMeasureTransport.countable_upperPatches
#print Bolza.WPNativeCoverMeasureTransport.pr_continuous
#print axioms Bolza.WPNativeCoverMeasureTransport.pr_continuous
#print Bolza.WPNativeCoverMeasureTransport.pr_measurable
#print axioms Bolza.WPNativeCoverMeasureTransport.pr_measurable
#print Bolza.WPNativeCoverMeasureTransport.source_measure_preserving
#print axioms Bolza.WPNativeCoverMeasureTransport.source_measure_preserving
#print Bolza.WPNativeCoverMeasureTransport.restricted_measure_preserving
#print axioms Bolza.WPNativeCoverMeasureTransport.restricted_measure_preserving
#print Bolza.WPNativeCoverMeasureTransport.restricted_map_eq
#print axioms Bolza.WPNativeCoverMeasureTransport.restricted_map_eq
#print Bolza.WPNativeCoverMeasureTransport.restricted_preimage_null
#print axioms Bolza.WPNativeCoverMeasureTransport.restricted_preimage_null
#print Bolza.WPNativeCoverMeasureTransport.preimage_null
#print axioms Bolza.WPNativeCoverMeasureTransport.preimage_null
#print Bolza.WPNativeCoverMeasureTransport.quasi_measure_preserving
#print axioms Bolza.WPNativeCoverMeasureTransport.quasi_measure_preserving
#print Bolza.WPNativeCoverMeasureTransport.ae_pullback
#print axioms Bolza.WPNativeCoverMeasureTransport.ae_pullback
#print Bolza.WPNativeCoverMeasureTransport.ae_eq_pullback
#print axioms Bolza.WPNativeCoverMeasureTransport.ae_eq_pullback
#print Bolza.WPNativeCoverMeasureTransport.aemeasurable_pullback
#print axioms Bolza.WPNativeCoverMeasureTransport.aemeasurable_pullback
#print Bolza.WPNativeCoverMeasureTransport.aestronglyMeasurable_pullback
#print axioms Bolza.WPNativeCoverMeasureTransport.aestronglyMeasurable_pullback
#print Bolza.WPNativeCoverMeasureTransport.ae_norm_bound
#print axioms Bolza.WPNativeCoverMeasureTransport.ae_norm_bound
#print Bolza.WPNativeCoverMeasureTransport.same_native_volume
#print axioms Bolza.WPNativeCoverMeasureTransport.same_native_volume
