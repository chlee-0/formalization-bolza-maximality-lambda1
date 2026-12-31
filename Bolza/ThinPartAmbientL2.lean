/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientWeakTests
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientL2
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- A countable cover by actual tangent chart bases, with no frame assumption. -/
structure Cover (h : LocalDisjoint Γ) where
  point : ℕ → Ambient Γ
  covers : (⋃ n, (localChart Γ h (point n).out).source) = Set.univ

/-- Second countability derives the cover of the actual quotient. -/
def canonicalCover (h : LocalDisjoint Γ) : Cover Γ h := by
  apply Classical.choice
  have hc : Set.univ ⊆ ⋃ q : Ambient Γ, (localChart Γ h q.out).source := by
    intro q _
    exact Set.mem_iUnion.mpr ⟨q,by
      have hh := localChart_cover Γ h q.out
      change Quotient.mk'' q.out ∈ (localChart Γ h q.out).source at hh
      simpa only [Quotient.out_eq] using hh⟩
  obtain ⟨f,hf⟩ := isLindelof_univ.indexed_countable_subcover
    (fun q : Ambient Γ => (localChart Γ h q.out).source) (fun q => (localChart Γ h q.out).open_source) hc
  exact ⟨⟨f,Set.eq_univ_of_forall (fun q => hf (Set.mem_univ q))⟩⟩

namespace Cover
variable {Γ} {h : LocalDisjoint Γ} (C : Cover Γ h)
def region (n : ℕ) : Set (Ambient Γ) := (localChart Γ h (C.point n).out).source
def cell (n : ℕ) : Set (Ambient Γ) := disjointed C.region n

theorem cell_measurable (n : ℕ) : MeasurableSet (C.cell n) :=
  MeasurableSet.disjointed (fun n => (localChart Γ h (C.point n).out).open_source.measurableSet) n

theorem cell_subset (n : ℕ) : C.cell n ⊆ C.region n := disjointed_le C.region n

theorem cell_disjoint : Pairwise (fun n m => Disjoint (C.cell n) (C.cell m)) :=
  disjoint_disjointed C.region

theorem cell_cover : (⋃ n, C.cell n) = Set.univ := by
  change (⋃ n, disjointed C.region n) = Set.univ
  rw [iUnion_disjointed]
  exact C.covers

theorem mem_cell (q : Ambient Γ) : ∃ n, q ∈ C.cell n := by
  have hq : q ∈ ⋃ n, C.cell n := by rw [C.cell_cover]; trivial
  exact Set.mem_iUnion.mp hq

theorem cell_agree {B : Type*} (f : ∀ n, C.cell n → B) (n m : ℕ) (q : Ambient Γ)
    (hn : q ∈ C.cell n) (hm : q ∈ C.cell m) : f n ⟨q,hn⟩ = f m ⟨q,hm⟩ := by
  by_cases he : n = m
  · subst m; rfl
  · exact False.elim ((Set.disjoint_left.mp (C.cell_disjoint he)) hn hm)

def glue {B : Type*} (f : ∀ n, C.cell n → B) : Ambient Γ → B :=
  Set.liftCover C.cell f (C.cell_agree f) C.cell_cover

theorem glue_of_mem {B : Type*} (f : ∀ n, C.cell n → B) {n : ℕ} {q : Ambient Γ}
    (hq : q ∈ C.cell n) : C.glue f q = f n ⟨q,hq⟩ := Set.liftCover_of_mem hq

theorem glue_measurable {B : Type*} [MeasurableSpace B] (f : ∀ n, C.cell n → B)
    (hf : ∀ n, Measurable (f n)) : Measurable (C.glue f) :=
  measurable_liftCover C.cell C.cell_measurable f hf (C.cell_agree f) C.cell_cover
end Cover

/-- The local Fermi coefficient is normalized at actual chart scale one. -/
def normalize (r : ℝ) (v : Plane) : Plane := (v.1,Real.cosh r*v.2)
def denormalize (r : ℝ) (v : Plane) : Plane := (v.1,v.2/Real.cosh r)

theorem normalize_inverse (r : ℝ) (v : Plane) :
    normalize r (denormalize r v) = v ∧ denormalize r (normalize r v) = v := by
  have hn := ne_of_gt (Real.cosh_pos r)
  constructor <;> ext <;> dsimp [normalize,denormalize] <;> field_simp [hn]

def localCoordinates (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q0 q : Ambient Γ) (v : Plane) : Plane := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let a := (trivializationAt Plane (TangentSpace P : Ambient Γ → Type) q0).continuousLinearMapAt ℝ q v
  exact normalize (localChart Γ h q0.out q).1 a

def localField (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q0 q : Ambient Γ) (v : Plane) : Plane := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  exact (trivializationAt Plane (TangentSpace P : Ambient Γ → Type) q0).symmL ℝ q
    (denormalize (localChart Γ h q0.out q).1 v)

theorem local_inverse (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q0 q : Ambient Γ)
    (hq : q ∈ (localChart Γ h q0.out).source) (v : Plane) :
    localCoordinates Γ h ha q0 q (localField Γ h ha q0 q v) = v ∧
      localField Γ h ha q0 q (localCoordinates Γ h ha q0 q v) = v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have hb : q ∈ (trivializationAt Plane (TangentSpace P : Ambient Γ → Type) q0).baseSet := hq
  constructor
  · unfold localCoordinates localField
    rw [Trivialization.continuousLinearMapAt_symmL _ hb]
    exact (normalize_inverse _ v).1
  · unfold localCoordinates localField
    rw [(normalize_inverse _ _).2,Trivialization.symmL_continuousLinearMapAt _ hb]

theorem local_metric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q0 q : Ambient Γ)
    (hq : q ∈ (localChart Γ h q0.out).source) (v u : Plane) :
    ThinPartAmbientMetric.metricMap Γ h ha q (localField Γ h ha q0 q v) (localField Γ h ha q0 q u) =
      v.1*u.1+v.2*u.2 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  unfold localField
  rw [ThinPartAmbientMetric.inverse_trivialization Γ h ha q0 q hq]
  have hm := ThinPartAmbientMetric.metric_chart Γ h ha q0.out (localChart Γ h q0.out q)
    (denormalize (localChart Γ h q0.out q).1 v) (denormalize (localChart Γ h q0.out q).1 u)
  rw [(localChart Γ h q0.out).left_inv hq] at hm
  refine hm.trans ?_
  unfold ThinPartCollarCylinder.metric denormalize
  have hn := ne_of_gt (Real.cosh_pos (localChart Γ h q0.out q).1)
  field_simp
  <;> ring

/-- An actual local bundle realization, continuous on the actual chart source. -/
theorem localField_continuous (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (q0 : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    Continuous (fun p : (localChart Γ h q0.out).source × Plane =>
      (⟨p.1.val,localField Γ h ha q0 p.1.val p.2⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let e := trivializationAt Plane (TangentSpace P : Ambient Γ → Type) q0
  have hc : Continuous (fun p : (localChart Γ h q0.out).source × Plane =>
      (p.1.val,denormalize (localChart Γ h q0.out p.1.val).1 p.2)) := by
    have hr : Continuous (fun q : (localChart Γ h q0.out).source => (localChart Γ h q0.out q).1) :=
      ((localChart Γ h q0.out).continuousOn.comp_continuous continuous_subtypeVal (fun q => q.property)).fst
    unfold denormalize
    exact (continuous_subtypeVal.comp continuous_fst).prodMk
      (continuous_snd.fst.prodMk (continuous_snd.snd.div (Real.continuous_cosh.comp (hr.comp continuous_fst))
        (fun p => ne_of_gt (Real.cosh_pos _))))
  have he := e.continuousOn_symm.comp_continuous hc (fun p => e.mem_target.mpr p.1.property)
  apply he.congr
  intro p
  change (⟨p.1.val,e.symm p.1.val (denormalize (localChart Γ h q0.out p.1.val).1 p.2)⟩ : TangentBundle P (Ambient Γ)) = _
  rw [← e.symmL_apply (R := ℝ) p.1.property]
  rfl

/-- Measurability of actual tangent sections gives measurable normalized local components. -/
theorem localCoordinates_measurable (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (q0 : Ambient Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    Measurable (fun q : (localChart Γ h q0.out).source => localCoordinates Γ h ha q0 q.val (X q.val)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  intro hX
  let e := trivializationAt Plane (TangentSpace P : Ambient Γ → Type) q0
  have hm : Measurable (fun q : (localChart Γ h q0.out).source =>
      (e (⟨q.val,X q.val⟩ : TangentBundle P (Ambient Γ))).2) := by
    have hx : Measurable (fun q : (localChart Γ h q0.out).source => (⟨q.val,X q.val⟩ : TangentBundle P (Ambient Γ))) := hX.comp measurable_subtypeVal
    exact (e.continuousOn.restrict.measurable.comp (hx.subtype_mk (h := fun q => e.mem_source.mpr q.property))).snd
  have hr : Measurable (fun q : (localChart Γ h q0.out).source => Real.cosh (localChart Γ h q0.out q.val).1) :=
    (Real.continuous_cosh.comp
      ((localChart Γ h q0.out).continuousOn.comp_continuous continuous_subtypeVal (fun q => q.property)).fst).measurable
  have he : (fun q : (localChart Γ h q0.out).source => localCoordinates Γ h ha q0 q.val (X q.val)) =
      fun q => normalize (localChart Γ h q0.out q.val).1 (e (⟨q.val,X q.val⟩ : TangentBundle P (Ambient Γ))).2 := by
    funext q
    unfold localCoordinates
    rw [Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ q.property]
  rw [he]
  exact hm.fst.prodMk (hr.mul hm.snd)

namespace Cover
variable {Γ} {h : LocalDisjoint Γ} (C : Cover Γ h)

def components (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) : Ambient Γ → Plane :=
  C.glue (fun n q => localCoordinates Γ h ha (C.point n) q.val (X q.val))

def field (ha : AnalyticAction Γ) (f : Ambient Γ → Plane) : Ambient Γ → Plane :=
  C.glue (fun n q => localField Γ h ha (C.point n) q.val (f q.val))

theorem components_of_mem (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) {n : ℕ} {q : Ambient Γ} (hq : q ∈ C.cell n) :
    C.components ha X q = localCoordinates Γ h ha (C.point n) q (X q) := C.glue_of_mem _ hq

theorem field_of_mem (ha : AnalyticAction Γ) (f : Ambient Γ → Plane) {n : ℕ} {q : Ambient Γ} (hq : q ∈ C.cell n) :
    C.field ha f q = localField Γ h ha (C.point n) q (f q) := C.glue_of_mem _ hq

theorem components_field (ha : AnalyticAction Γ) (f : Ambient Γ → Plane) (q : Ambient Γ) : C.components ha (C.field ha f) q = f q := by
  obtain ⟨n,hn⟩ := C.mem_cell q
  rw [C.components_of_mem ha _ hn,C.field_of_mem ha _ hn]
  exact (local_inverse Γ h ha (C.point n) q (C.cell_subset n hn) (f q)).1

theorem field_components (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) (q : Ambient Γ) : C.field ha (C.components ha X) q = X q := by
  obtain ⟨n,hn⟩ := C.mem_cell q
  rw [C.field_of_mem ha _ hn,C.components_of_mem ha _ hn]
  exact (local_inverse Γ h ha (C.point n) q (C.cell_subset n hn) (X q)).2

theorem field_metric (ha : AnalyticAction Γ) (f g : Ambient Γ → Plane) (q : Ambient Γ) :
    ThinPartAmbientMetric.metricMap Γ h ha q (C.field ha f q) (C.field ha g q) =
      (f q).1*(g q).1+(f q).2*(g q).2 := by
  obtain ⟨n,hn⟩ := C.mem_cell q
  rw [C.field_of_mem ha _ hn,C.field_of_mem ha _ hn]
  exact local_metric Γ h ha (C.point n) q (C.cell_subset n hn) (f q) (g q)

theorem field_measurable (ha : AnalyticAction Γ) (f : Ambient Γ → Plane) (hf : Measurable f) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,C.field ha f q⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  have hm := C.glue_measurable (fun n q =>
    (⟨q.val,localField Γ h ha (C.point n) q.val (f q.val)⟩ : TangentBundle P (Ambient Γ))) (fun n =>
      (localField_continuous Γ h ha (C.point n)).measurable.comp
        ((measurable_subtypeVal.subtype_mk (h := fun q => C.cell_subset n q.property)).prodMk
          (hf.comp measurable_subtypeVal)))
  convert hm using 1
  funext q
  obtain ⟨n,hn⟩ := C.mem_cell q
  rw [C.glue_of_mem _ hn,C.field_of_mem ha _ hn]

theorem components_measurable (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) → Measurable (C.components ha X) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  exact C.glue_measurable _ (fun n =>
    (localCoordinates_measurable Γ h ha (C.point n) X hX).comp
      (measurable_subtypeVal.subtype_mk (h := fun q => C.cell_subset n q.property)))

open scoped Bundle in
theorem norm_sq (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    @norm (TangentSpace P q) _ (X q)^2 = (C.components ha X q).1^2+(C.components ha X q).2^2 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [← real_inner_self_eq_norm_sq (F := TangentSpace P q),ThinPartAmbientMetric.installed_inner]
  have he := C.field_metric ha (C.components ha X) (C.components ha X) q
  rw [C.field_components ha] at he
  simpa only [pow_two] using he
end Cover

abbrev Scalar (h : LocalDisjoint Γ) := Lp ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h)
/-- Two normalized scalar L2 slots form the genuine Hilbert model for tangent fields. -/
abbrev Tangent (h : LocalDisjoint Γ) := PiLp 2 (fun _ : Fin 2 => Scalar Γ h)

theorem tangent_complete (h : LocalDisjoint Γ) : CompleteSpace (Tangent Γ h) := inferInstance

def tangentInnerProduct (h : LocalDisjoint Γ) : InnerProductSpace ℝ (Tangent Γ h) := inferInstance

theorem scalar_norm_sq (h : LocalDisjoint Γ) (s : Scalar Γ h) :
    ‖s‖^2 = ∫ q, (s q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards with q
  simp [pow_two]

theorem tangent_norm_sq (h : LocalDisjoint Γ) (s : Tangent Γ h) :
    ‖s‖^2 = ‖s 0‖^2+‖s 1‖^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp [Fin.sum_univ_succ,real_inner_self_eq_norm_sq]

namespace Cover
variable {Γ} {h : LocalDisjoint Γ} (C : Cover Γ h)

/-- Actual L2 representatives reconstruct a genuine Borel tangent-bundle section. -/
def realization (ha : AnalyticAction Γ) (s : Tangent Γ h) : Ambient Γ → Plane := C.field ha (fun q => (s 0 q,s 1 q))

theorem realization_measurable (ha : AnalyticAction Γ) (s : Tangent Γ h) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,C.realization ha s q⟩ : TangentBundle P (Ambient Γ))) :=
  C.field_measurable ha _ ((Lp.stronglyMeasurable (s 0)).measurable.prodMk (Lp.stronglyMeasurable (s 1)).measurable)

theorem realization_components (ha : AnalyticAction Γ) (s : Tangent Γ h) (q : Ambient Γ) :
    C.components ha (C.realization ha s) q = (s 0 q,s 1 q) := C.components_field ha _ q

open scoped Bundle in
theorem realization_norm_sq (ha : AnalyticAction Γ) (s : Tangent Γ h) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    @norm (TangentSpace P q) _ (C.realization ha s q)^2 = (s 0 q)^2+(s 1 q)^2 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [C.norm_sq ha,C.realization_components ha]

open scoped Bundle in
theorem realization_energy (ha : AnalyticAction Γ) (s : Tangent Γ h) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => @norm (TangentSpace P q) _ (C.realization ha s q)^2) (ThinPartAmbientVolume.metricVolume Γ h) ∧
    (∫ q, @norm (TangentSpace P q) _ (C.realization ha s q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h) = ‖s‖^2 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hr := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (s 0))).mp (Lp.memLp (s 0))
  have hs := (memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable (s 1))).mp (Lp.memLp (s 1))
  simp_rw [C.realization_norm_sq ha]
  refine ⟨hr.add hs,?_⟩
  rw [integral_add hr hs,← scalar_norm_sq Γ h,← scalar_norm_sq Γ h,tangent_norm_sq Γ h]

open scoped Bundle in
theorem components_memLp (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    Integrable (fun q => @norm (TangentSpace P q) _ (X q)^2) (ThinPartAmbientVolume.metricVolume Γ h) →
    MemLp (fun q => (C.components ha X q).1) 2 (ThinPartAmbientVolume.metricVolume Γ h) ∧
    MemLp (fun q => (C.components ha X q).2) 2 (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hX hN
  have hm := C.components_measurable ha X hX
  constructor
  · apply (memLp_two_iff_integrable_sq hm.fst.aestronglyMeasurable).2
    apply hN.mono' (hm.fst.pow_const 2).aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),C.norm_sq ha]
    nlinarith [sq_nonneg (C.components ha X q).2]
  · apply (memLp_two_iff_integrable_sq hm.snd.aestronglyMeasurable).2
    apply hN.mono' (hm.snd.pow_const 2).aestronglyMeasurable
    filter_upwards with q
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),C.norm_sq ha]
    nlinarith [sq_nonneg (C.components ha X q).1]

open scoped Bundle in
/-- Surjectivity onto all actual Borel square-integrable tangent fields, modulo a.e. equality. -/
theorem exists_realization (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    Integrable (fun q => @norm (TangentSpace P q) _ (X q)^2) (ThinPartAmbientVolume.metricVolume Γ h) →
    ∃ s : Tangent Γ h, ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, C.realization ha s q = X q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hX hN
  obtain ⟨hr,hs⟩ := C.components_memLp ha X hX hN
  let s : Tangent Γ h := WithLp.toLp 2 ![hr.toLp _,hs.toLp _]
  refine ⟨s,?_⟩
  filter_upwards [hr.coeFn_toLp,hs.coeFn_toLp] with q hq hq'
  change C.field ha (fun q => ((hr.toLp _) q,(hs.toLp _) q)) q = X q
  obtain ⟨n,hn⟩ := C.mem_cell q
  rw [C.field_of_mem ha _ hn,hq,hq']
  change localField Γ h ha (C.point n) q (C.components ha X q) = X q
  rw [C.components_of_mem ha X hn]
  exact (local_inverse Γ h ha (C.point n) q (C.cell_subset n hn) (X q)).2

/-- Equality of tangent Hilbert classes is exactly a.e. equality of actual reconstructed fields. -/
theorem realization_injective (ha : AnalyticAction Γ) (s t : Tangent Γ h)
    (he : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, C.realization ha s q = C.realization ha t q) : s = t := by
  apply (WithLp.equiv 2 _).injective
  funext i
  apply Lp.ext
  filter_upwards [he] with q hq
  obtain ⟨n,hn⟩ := C.mem_cell q
  have hh := congrArg (localCoordinates Γ h ha (C.point n) q) hq
  have hs := C.realization_components ha s q
  have ht := C.realization_components ha t q
  rw [C.components_of_mem ha _ hn] at hs ht
  have hp : (s 0 q,s 1 q) = (t 0 q,t 1 q) := hs.symm.trans (hh.trans ht)
  fin_cases i
  · exact congrArg Prod.fst hp
  · exact congrArg Prod.snd hp

open scoped Bundle in
theorem realization_pairing (ha : AnalyticAction Γ) (s : Tangent Γ h) (X : Ambient Γ → Plane) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    @inner ℝ (TangentSpace P q) _ (C.realization ha s q) (X q) =
      s 0 q*(C.components ha X q).1+s 1 q*(C.components ha X q).2 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [ThinPartAmbientMetric.installed_inner]
  have hm := C.field_metric ha (fun q => (s 0 q,s 1 q)) (C.components ha X) q
  rw [C.field_components ha] at hm
  exact hm

/-- Normalized components of every actual compact C1 test are genuine scalar L2 loads. -/
theorem test_components_memLp (ha : AnalyticAction Γ) (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    MemLp (fun q => (C.components ha X.field q).1) 2 (ThinPartAmbientVolume.metricVolume Γ h) ∧
    MemLp (fun q => (C.components ha X.field q).2) 2 (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hn := (memLp_two_iff_integrable_sq (ThinPartAmbientWeakTests.normLoad_continuous Γ h ha X).aestronglyMeasurable).mp
    (ThinPartAmbientWeakTests.normLoad_memLp Γ h ha X)
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  exact C.components_memLp ha X.field X.regular.continuous.measurable hn

open scoped Bundle in
theorem test_pairing_integrable (ha : AnalyticAction Γ) (s : Tangent Γ h)
    (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => @inner ℝ (TangentSpace P q) _ (C.realization ha s q) (X.field q))
      (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  obtain ⟨hr,hs⟩ := C.test_components_memLp ha X
  simp_rw [C.realization_pairing ha]
  exact ((Lp.memLp (s 0)).integrable_mul hr).add ((Lp.memLp (s 1)).integrable_mul hs)
end Cover

namespace Cover
variable {Γ} {h : LocalDisjoint Γ} (C : Cover Γ h)

theorem field_add (ha : AnalyticAction Γ) (f g : Ambient Γ → Plane) (q : Ambient Γ) :
    C.field ha (f+g) q = C.field ha f q+C.field ha g q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  obtain ⟨n,hn⟩ := C.mem_cell q
  rw [C.field_of_mem ha (f+g) hn,C.field_of_mem ha f hn,C.field_of_mem ha g hn]
  unfold localField
  have hd : denormalize (localChart Γ h (C.point n).out q).1 ((f+g) q) =
      denormalize (localChart Γ h (C.point n).out q).1 (f q)+denormalize (localChart Γ h (C.point n).out q).1 (g q) := by
    ext <;> simp [denormalize,add_div]
  rw [hd,map_add]

theorem field_smul (ha : AnalyticAction Γ) (c : ℝ) (f : Ambient Γ → Plane) (q : Ambient Γ) :
    C.field ha (c • f) q = c • C.field ha f q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  obtain ⟨n,hn⟩ := C.mem_cell q
  rw [C.field_of_mem ha (c • f) hn,C.field_of_mem ha f hn]
  unfold localField
  have hd : denormalize (localChart Γ h (C.point n).out q).1 ((c • f) q) =
      c • denormalize (localChart Γ h (C.point n).out q).1 (f q) := by
    ext <;> simp [denormalize,mul_div_assoc]
  rw [hd,map_smul]

open scoped Bundle in
theorem realization_inner (ha : AnalyticAction Γ) (s t : Tangent Γ h) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    inner ℝ s t = ∫ q, @inner ℝ (TangentSpace P q) _ (C.realization ha s q) (C.realization ha t q)
      ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hp (a b : Scalar Γ h) : inner ℝ a b = ∫ q, a q*b q ∂ThinPartAmbientVolume.metricVolume Γ h := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards with q
    simp [mul_comm]
  simp_rw [C.realization_pairing ha,C.realization_components ha]
  have h0 : Integrable (fun q => s 0 q*t 0 q) (ThinPartAmbientVolume.metricVolume Γ h) :=
    (Lp.memLp (s 0)).integrable_mul (Lp.memLp (t 0))
  have h1 : Integrable (fun q => s 1 q*t 1 q) (ThinPartAmbientVolume.metricVolume Γ h) :=
    (Lp.memLp (s 1)).integrable_mul (Lp.memLp (t 1))
  rw [integral_add h0 h1]
  simp [PiLp.inner_apply,Fin.sum_univ_succ,hp]
end Cover

/-- The actual cyclic compact test has unit normalized-coordinate square in every derived cover. -/
theorem genuine_coordinates (ell : ℝ) [NeZero ell]
    (C : Cover (periodGroup ell) (cyclic_localDisjoint ell)) :
    let q := (cyclicHomeomorph ell) (ThinPartFermiTangent.parameter ell (0,0))
    (C.components (cyclic_analytic ell) (ThinPartAmbientWeakTests.cyclicField ell) q).1^2+
      (C.components (cyclic_analytic ell) (ThinPartAmbientWeakTests.cyclicField ell) q).2^2 = 1 := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  letI := analytic_manifold (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
  letI : RiemannianBundle (fun q : Ambient (periodGroup ell) => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
  let q := (cyclicHomeomorph ell) (ThinPartFermiTangent.parameter ell (0,0))
  have hn := C.norm_sq (cyclic_analytic ell) (ThinPartAmbientWeakTests.cyclicField ell) q
  exact hn.symm.trans (ThinPartAmbientWeakTests.genuine_unit_test ell)

end Bolza.ThinPartAmbientL2
