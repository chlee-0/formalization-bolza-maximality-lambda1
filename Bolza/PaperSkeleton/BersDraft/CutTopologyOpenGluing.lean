/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.ContinuousOn

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyOpenGluing

open Set Topology

structure Patch (M : Type*) [TopologicalSpace M] where
  source : Set M
  target : Set M
  source_open : IsOpen source
  target_open : IsOpen target
  chart : source ≃ₜ target

variable {M ι : Type*} [TopologicalSpace M]

def Patch.symm (P : Patch M) : Patch M :=
  ⟨P.target, P.source, P.target_open, P.source_open, P.chart.symm⟩

def Patch.ofEmbeddings {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {e : U → M} {f : V → M} (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
    (j : U ≃ₜ V) : Patch M :=
  ⟨range e, range f, he.isOpen_range, hf.isOpen_range,
    (he.isEmbedding.toHomeomorph.symm.trans j).trans hf.isEmbedding.toHomeomorph⟩

theorem Patch.ofEmbeddings_apply {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {e : U → M} {f : V → M} (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
    (j : U ≃ₜ V) (x : U) :
    ((Patch.ofEmbeddings he hf j).chart ⟨e x, mem_range_self x⟩).val = f (j x) := by
  change f (j (he.isEmbedding.toHomeomorph.symm (he.isEmbedding.toHomeomorph x))) = f (j x)
  rw [Homeomorph.symm_apply_apply]

theorem Patch.ofEmbeddings_symm_apply {U V : Type*} [TopologicalSpace U] [TopologicalSpace V]
    {e : U → M} {f : V → M} (he : IsOpenEmbedding e) (hf : IsOpenEmbedding f)
    (j : U ≃ₜ V) (y : V) :
    ((Patch.ofEmbeddings he hf j).chart.symm ⟨f y, mem_range_self y⟩).val = e (j.symm y) := by
  change e (j.symm (hf.isEmbedding.toHomeomorph.symm (hf.isEmbedding.toHomeomorph y))) = e (j.symm y)
  rw [Homeomorph.symm_apply_apply]

def Agree (P : ι → Patch M) : Prop :=
  ∀ (i j : ι) (x : M) (hi : x ∈ (P i).source) (hj : x ∈ (P j).source),
    ((P i).chart ⟨x, hi⟩).val = ((P j).chart ⟨x, hj⟩).val

private theorem exists_gluedMap {U V : Set M} (P : ι → Patch M)
    (hU : (⋃ i, (P i).source) = U) (hV : (⋃ i, (P i).target) = V) (ha : Agree P) :
    ∃ f : U → V, Continuous f ∧ ∀ i (x : U) (hx : x.val ∈ (P i).source),
      (f x).val = ((P i).chart ⟨x.val, hx⟩).val := by
  have hindex (x : U) : ∃ i, x.val ∈ (P i).source := by
    apply mem_iUnion.mp
    rw [hU]
    exact x.property
  let f (x : U) : V :=
    let i := (hindex x).choose
    let y := (P i).chart ⟨x.val, (hindex x).choose_spec⟩
    ⟨y.val, by rw [← hV]; exact mem_iUnion.mpr ⟨i, y.property⟩⟩
  have hpatch (i : ι) (x : U) (hx : x.val ∈ (P i).source) :
      (f x).val = ((P i).chart ⟨x.val, hx⟩).val :=
    ha _ i x.val (hindex x).choose_spec hx
  refine ⟨f, ?_, hpatch⟩
  let pullback (i : ι) : Set U := Subtype.val ⁻¹' (P i).source
  have hcover : (⋃ i, pullback i) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr (hindex x)
  have hopen (i : ι) : IsOpen (pullback i) := (P i).source_open.preimage continuous_subtypeVal
  have hlocal (i : ι) : ContinuousOn (fun x : U => (f x).val) (pullback i) := by
    apply continuousOn_iff_continuous_restrict.mpr
    let incl (x : pullback i) : (P i).source := ⟨x.val.val, x.property⟩
    have hi : Continuous incl := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
    refine (continuous_subtypeVal.comp ((P i).chart.continuous.comp hi)).congr ?_
    intro x
    exact (hpatch i x.val x.property).symm
  exact (continuous_of_continuousOn_iUnion_of_isOpen hlocal hopen hcover).subtype_mk _

private theorem glued_left_inv {U V : Set M} (P : ι → Patch M)
    (hU : (⋃ i, (P i).source) = U) (f : U → V) (g : V → U)
    (hf : ∀ i (x : U) (hx : x.val ∈ (P i).source),
      (f x).val = ((P i).chart ⟨x.val, hx⟩).val)
    (hg : ∀ i (y : V) (hy : y.val ∈ (P i).target),
      (g y).val = ((P i).chart.symm ⟨y.val, hy⟩).val) : Function.LeftInverse g f := by
  intro x
  have hx : x.val ∈ ⋃ i, (P i).source := hU.symm ▸ x.property
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  have ht : (f x).val ∈ (P i).target := by
    rw [hf i x hi]
    exact ((P i).chart ⟨x.val, hi⟩).property
  apply Subtype.ext
  rw [hg i (f x) ht]
  have he : (⟨(f x).val, ht⟩ : (P i).target) = (P i).chart ⟨x.val, hi⟩ :=
    Subtype.ext (hf i x hi)
  rw [he, Homeomorph.symm_apply_apply]

/-- Local homeomorphisms that agree in both directions glue on their open covers. -/
theorem exists_glued_homeomorph {U V : Set M} (P : ι → Patch M)
    (hU : (⋃ i, (P i).source) = U) (hV : (⋃ i, (P i).target) = V)
    (ha : Agree P) (hb : Agree (fun i => (P i).symm)) :
    ∃ e : U ≃ₜ V, ∀ i (x : U) (hx : x.val ∈ (P i).source),
      (e x).val = ((P i).chart ⟨x.val, hx⟩).val := by
  obtain ⟨f, hf, hfp⟩ := exists_gluedMap P hU hV ha
  obtain ⟨g, hg, hgp⟩ := exists_gluedMap (fun i => (P i).symm) hV hU hb
  have hfg := glued_left_inv P hU f g hfp hgp
  have hgf := glued_left_inv (fun i => (P i).symm) hV g f hgp hfp
  exact ⟨⟨⟨f, g, hfg, hgf⟩, hf, hg⟩, hfp⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyOpenGluing
