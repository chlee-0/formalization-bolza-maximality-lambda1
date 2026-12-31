/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeCoverLocalInverse
public import Bolza.ThinPartCoverAtlasCompatibility
public import Mathlib.Analysis.Complex.CauchyIntegral
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeComplexCover
open Complex Set Topology Filter Bundle
open scoped Manifold ContDiff ComplexConjugate UpperHalfPlane
open GluedCurve CurveAtlas LocalConformalFrame
open WPNativeCoverDifferential WPNativeCoverCoordinates WPNativeCoverOrientation WPNativeCoverLocalInverse
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "CC" => 𝓘(ℂ,ℂ)
section Chart
variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold CC ω X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold CC ω Y]
  (f : X→Y) (e : OpenPartialHomeomorph X ℂ) (he : e∈atlas ℂ X)
  (d : OpenPartialHomeomorph Y ℂ) (hd : d∈atlas ℂ Y)
  (x : X) (hx : x∈e.source) (hy : f x∈d.source)

include he hd hx hy in
theorem manifold_of_expression (hc : ContinuousAt f x)
    (ha : ContDiffAt ℂ ω (fun w=>d (f (e.symm w))) (e x)) :
    ContMDiffAt CC CC ω f x := by
  rw [contMDiffAt_iff_of_mem_maximalAtlas
    (IsManifold.subset_maximalAtlas (I:=CC) (n:=ω) he)
    (IsManifold.subset_maximalAtlas (I:=CC) (n:=ω) hd) hx hy]
  refine ⟨hc,?_⟩
  simpa only [OpenPartialHomeomorph.extend_coe,OpenPartialHomeomorph.extend_coe_symm,
    modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.comp_id,
    Function.id_comp,Function.comp_def,id_eq] using ha.contDiffWithinAt (s:=range CC)
end Chart

section Partial
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  (e : OpenPartialHomeomorph X ℂ) (v : OpenPartialHomeomorph Y X)
  (d : OpenPartialHomeomorph Y ℂ)

theorem target_member (p : Y) (hp : p∈v.source) (hd : p∈d.source) (he : v p∈e.source) :
    d p∈(coordinatePartial e v d).target := by
  have hs : e (v p)∈(coordinatePartial e v d).source := by
    change (e (v p)∈e.target ∧ e.symm (e (v p))∈v.target) ∧
      v.symm (e.symm (e (v p)))∈d.source
    rw [e.left_inv he,v.left_inv hp]
    exact ⟨⟨e.map_source he,v.map_source hp⟩,hd⟩
  have hh : coordinatePartial e v d (e (v p))=d p := by
    change d (v.symm (e.symm (e (v p))))=d p
    rw [e.left_inv he,v.left_inv hp]
  exact hh ▸ (coordinatePartial e v d).map_source hs
end Partial

section Introduction
variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]

theorem localDiffeomorph_of_actual_inverse (f : X→Y) (hf : ContMDiff CC CC ω f)
    (v : OpenPartialHomeomorph Y X) (hv : ContMDiffOn CC CC ω v v.source)
    (heq : EqOn f v.symm v.target) (x : X) (hx : x∈v.target) :
    IsLocalDiffeomorphAt CC CC ω f x := by
  let φ : PartialDiffeomorph CC CC X Y ω := {
    toPartialEquiv := {
      v.symm.toPartialEquiv with
      toFun := f
      map_source' := by
        intro z hz
        rw [heq hz]
        exact v.symm.map_source hz
      left_inv' := by
        intro z hz
        rw [heq hz]
        exact v.right_inv hz
      right_inv' := by
        intro p hp
        change f (v p)=p
        exact (heq (v.map_source hp)).trans (v.left_inv hp) }
    open_source := v.open_target
    open_target := v.open_source
    contMDiffOn_toFun := hf.contMDiffOn
    contMDiffOn_invFun := hv }
  exact φ.isLocalDiffeomorphAt CC CC ω hx
end Introduction

theorem inverse_agreement {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X→Y) (v w : OpenPartialHomeomorph Y X)
    (hl : ∀ z,z∈v.target→v (f z)=z)
    (hr : ∀ p,p∈w.source→f (w p)=p) :
    EqOn v w (w.source ∩ w ⁻¹' v.target) := by
  intro p hp
  have h := hl (w p) hp.2
  rw [hr p hp.1] at h
  exact h

theorem inverse_germ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : X→Y) (v w : OpenPartialHomeomorph Y X)
    (hl : ∀ z,z∈v.target→v (f z)=z)
    (hr : ∀ p,p∈w.source→f (w p)=p)
    (x : X) (hx : x∈v.target) (hy : f x∈w.source) (hcenter : w (f x)=x) :
    (v : Y→X)=ᶠ[nhds (f x)] w := by
  have ho := w.isOpen_inter_preimage v.open_target
  have hm : f x∈w.source ∩ w ⁻¹' v.target := ⟨hy,by simpa only [Set.mem_preimage,hcenter] using hx⟩
  exact Filter.eventuallyEq_of_mem (ho.mem_nhds hm) (inverse_agreement f v w hl hr)
section Actual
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

include hr hpos hbase hg0 hpositive in
theorem coordinate_analytic (zc : ℍ) (i : Bool) (k : Kind) :
    AnalyticOnNhd ℂ (coordinateHomeomorph pr0 sm0 zc i k)
      (coordinateHomeomorph pr0 sm0 zc i k).source ∧
    AnalyticOnNhd ℂ (coordinateHomeomorph pr0 sm0 zc i k).symm
      (coordinateHomeomorph pr0 sm0 zc i k).target := by
  have h := coordinate_biholomorphic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive zc i k
  exact ⟨h.1.analyticOnNhd (coordinateHomeomorph pr0 sm0 zc i k).open_source,
    h.2.analyticOnNhd (coordinateHomeomorph pr0 sm0 zc i k).open_target⟩

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_complex_analytic : ContMDiff CC CC ω pr0 := by
  intro z
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (pr0 z)
  have hs := coordinate_source_mem pr0 sm0 z i k hp
  have hA := (coordinate_analytic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive z i k).1 _ hs
  have heq : coordinateMap pr0 i k z =ᶠ[nhds (z:ℂ)] coordinateHomeomorph pr0 sm0 z i k := by
    filter_upwards [(coordinateHomeomorph pr0 sm0 z i k).open_source.mem_nhds hs] with w hw
    exact (coordinate_forward_eq pr0 sm0 z i k w hw).symm
  have hExp : ContDiffAt ℂ ω (coordinateMap pr0 i k z) (z:ℂ) :=
    hA.contDiffAt.congr_of_eventuallyEq heq
  exact manifold_of_expression pr0 (chartAt ℂ z) (chart_mem_atlas ℂ z)
    (chart i k) (chart_mem i k) z (mem_chart_source ℂ z) hp
    (cover_analytic pr0 sm0).continuous.continuousAt hExp

include hr hpos hbase hg0 hpositive in
theorem actual_inverse_complex_analytic (zc : ℍ) (p : Space)
    (hp : p∈(inverseHomeomorph pr0 sm0 zc).source) :
    ContMDiffAt CC CC ω (inverseHomeomorph pr0 sm0 zc) p := by
  obtain ⟨i,k,hd⟩ := CurveAtlas.cover p
  have he : inverseHomeomorph pr0 sm0 zc p∈(chartAt ℂ zc).source :=
    mem_chart_source ℂ (inverseHomeomorph pr0 sm0 zc p)
  have hy := target_member (chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc) (chart i k) p hp hd he
  have hA := (coordinate_analytic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive zc i k).2 _ hy
  have hExp : ContDiffAt ℂ ω
      (fun w=>(chartAt ℂ zc) (inverseHomeomorph pr0 sm0 zc ((chart i k).symm w)))
      ((chart i k) p) := hA.contDiffAt
  exact manifold_of_expression (inverseHomeomorph pr0 sm0 zc) (chart i k) (chart_mem i k)
    (chartAt ℂ zc) (chart_mem_atlas ℂ zc) p hd he
    ((inverseHomeomorph pr0 sm0 zc).continuousOn.continuousAt
      ((inverseHomeomorph pr0 sm0 zc).open_source.mem_nhds hp)) hExp

include sm0 hr hpos hbase hg0 hpositive in
theorem actual_complex_localDiffeomorph : IsLocalDiffeomorph CC CC ω pr0 := by
  apply isLocalDiffeomorph_iff.mpr
  intro zc
  exact localDiffeomorph_of_actual_inverse pr0
    (actual_complex_analytic pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive)
    (inverseHomeomorph pr0 sm0 zc)
    (fun p hp=>(actual_inverse_complex_analytic pr0 sm0 C rho hr hpos g0 hbase hg0
      zbase hpositive zc p hp).contMDiffWithinAt)
    (actual_forward_eq pr0 sm0 zc) zc (inverse_target_mem pr0 sm0 zc)

/-- The complex predicate may select another inverse. This data does not identify
its global filler with the original REAL inverse; local agreement is proved below. -/
def complexInverseHomeomorph (zc : ℍ) : OpenPartialHomeomorph Space ℍ :=
  (isLocalDiffeomorph_iff.mp (actual_complex_localDiffeomorph pr0 sm0 C rho hr hpos g0 hbase hg0
    zbase hpositive) zc).localInverse.toOpenPartialHomeomorph

include hr hpos hbase hg0 hpositive in
theorem actual_complex_inverse_center (zc : ℍ) :
    pr0 zc∈(complexInverseHomeomorph pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive zc).source ∧
    complexInverseHomeomorph pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive zc (pr0 zc)=zc := by
  have h := isLocalDiffeomorph_iff.mp
    (actual_complex_localDiffeomorph pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive) zc
  exact ⟨h.localInverse_mem_source,h.localInverse_left_inv h.localInverse_mem_target⟩

include hr hpos hbase hg0 hpositive in
theorem actual_inverse_germ (zc : ℍ) :
    (inverseHomeomorph pr0 sm0 zc : Space→ℍ)=ᶠ[nhds (pr0 zc)]
      complexInverseHomeomorph pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive zc := by
  have h := isLocalDiffeomorph_iff.mp
    (actual_complex_localDiffeomorph pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive) zc
  exact inverse_germ pr0 (inverseHomeomorph pr0 sm0 zc)
    (complexInverseHomeomorph pr0 sm0 C rho hr hpos g0 hbase hg0 zbase hpositive zc)
    (inverse_left pr0 sm0 zc) (fun p hp=>h.localInverse_right_inv hp) zc
    (inverse_target_mem pr0 sm0 zc) h.localInverse_mem_source
    (h.localInverse_left_inv h.localInverse_mem_target)
end Actual

section Quotient
variable (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (pr0 : ℍ→Space)
  (e0 : ThinPartEmbeddedCollar.Ambient Γ0 ≃ₜ Space)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)
include ep0 in
theorem actual_surjective : Function.Surjective pr0 := by
  intro p
  refine ⟨(e0.symm p).out,?_⟩
  rw [← ep0]
  change e0 (Quotient.mk _ (Quotient.out (e0.symm p)))=p
  rw [Quotient.out_eq,e0.apply_symm_apply]
include ep0 in
theorem actual_fiber_iff (z u : ℍ) :
    pr0 z=pr0 u ↔ ∃ g : Γ0,(g : ℍ≃ᵢℍ) z=u := by
  rw [←ep0 z,←ep0 u,e0.injective.eq_iff]
  exact ThinPartEmbeddedCollar.ambientProjection_eq_iff Γ0 z u
include ep0 in
theorem actual_deck_invariant (g : Γ0) (z : ℍ) : pr0 ((g : ℍ≃ᵢℍ) z)=pr0 z := by
  rw [←ep0,←ep0,ThinPartAmbientCharts.projection_invariant]
include ep0 in
theorem actual_covering (h0 : ThinPartAmbientCharts.LocalDisjoint Γ0) : IsCoveringMap pr0 := by
  have h := (ThinPartAmbientCharts.projection_covering Γ0 h0).homeomorph_comp e0
  have he : e0 ∘ ThinPartEmbeddedCollar.ambientProjection Γ0=pr0 := funext ep0
  rw [he] at h
  exact h
end Quotient
end Bolza.WPNativeComplexCover

run_cmd do
  for n in [
      ``Bolza.WPNativeComplexCover.manifold_of_expression,
      ``Bolza.WPNativeComplexCover.target_member,
      ``Bolza.WPNativeComplexCover.localDiffeomorph_of_actual_inverse,
      ``Bolza.WPNativeComplexCover.inverse_agreement,
      ``Bolza.WPNativeComplexCover.inverse_germ,
      ``Bolza.WPNativeComplexCover.coordinate_analytic,
      ``Bolza.WPNativeComplexCover.actual_complex_analytic,
      ``Bolza.WPNativeComplexCover.actual_inverse_complex_analytic,
      ``Bolza.WPNativeComplexCover.actual_complex_localDiffeomorph,
      ``Bolza.WPNativeComplexCover.complexInverseHomeomorph,
      ``Bolza.WPNativeComplexCover.actual_complex_inverse_center,
      ``Bolza.WPNativeComplexCover.actual_inverse_germ,
      ``Bolza.WPNativeComplexCover.actual_surjective,
      ``Bolza.WPNativeComplexCover.actual_fiber_iff,
      ``Bolza.WPNativeComplexCover.actual_deck_invariant,
      ``Bolza.WPNativeComplexCover.actual_covering] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeComplexCover.manifold_of_expression
#print axioms Bolza.WPNativeComplexCover.manifold_of_expression
#print Bolza.WPNativeComplexCover.target_member
#print axioms Bolza.WPNativeComplexCover.target_member
#print Bolza.WPNativeComplexCover.localDiffeomorph_of_actual_inverse
#print axioms Bolza.WPNativeComplexCover.localDiffeomorph_of_actual_inverse
#print Bolza.WPNativeComplexCover.inverse_agreement
#print axioms Bolza.WPNativeComplexCover.inverse_agreement
#print Bolza.WPNativeComplexCover.inverse_germ
#print axioms Bolza.WPNativeComplexCover.inverse_germ
#print Bolza.WPNativeComplexCover.coordinate_analytic
#print axioms Bolza.WPNativeComplexCover.coordinate_analytic
#print Bolza.WPNativeComplexCover.actual_complex_analytic
#print axioms Bolza.WPNativeComplexCover.actual_complex_analytic
#print Bolza.WPNativeComplexCover.actual_inverse_complex_analytic
#print axioms Bolza.WPNativeComplexCover.actual_inverse_complex_analytic
#print Bolza.WPNativeComplexCover.actual_complex_localDiffeomorph
#print axioms Bolza.WPNativeComplexCover.actual_complex_localDiffeomorph
#print Bolza.WPNativeComplexCover.complexInverseHomeomorph
#print axioms Bolza.WPNativeComplexCover.complexInverseHomeomorph
#print Bolza.WPNativeComplexCover.actual_complex_inverse_center
#print axioms Bolza.WPNativeComplexCover.actual_complex_inverse_center
#print Bolza.WPNativeComplexCover.actual_inverse_germ
#print axioms Bolza.WPNativeComplexCover.actual_inverse_germ
#print Bolza.WPNativeComplexCover.actual_surjective
#print axioms Bolza.WPNativeComplexCover.actual_surjective
#print Bolza.WPNativeComplexCover.actual_fiber_iff
#print axioms Bolza.WPNativeComplexCover.actual_fiber_iff
#print Bolza.WPNativeComplexCover.actual_deck_invariant
#print axioms Bolza.WPNativeComplexCover.actual_deck_invariant
#print Bolza.WPNativeComplexCover.actual_covering
#print axioms Bolza.WPNativeComplexCover.actual_covering
