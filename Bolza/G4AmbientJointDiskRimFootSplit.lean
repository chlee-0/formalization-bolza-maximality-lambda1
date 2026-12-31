/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs
public import Mathlib.Topology.Subpath
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientJointDiskRimFootSplit

open Set TauCeti
open PaperSkeleton.MetricPants.PlanarCrosscutExhaustion.Inputs (CuffArcs)

private theorem span_on_one_bank {J : Set ℂ} {x y l r : ℂ}
    (C : CuffArcs J x y) (a : Path l r) (ha : range a ⊆ J)
    {s t : unitInterval} (hst : s < t)
    (haway : ∀ v ∈ Ioo s t, a v ∉ ({x, y} : Set ℂ)) :
    ∃ i : Bool, range (a.subpath s t) ⊆ range (C.arc i) := by
  have hsub : a '' Ioo s t ⊆ range (C.arc false) ∪ range (C.arc true) :=
    (image_subset_range _ _).trans (ha.trans C.union_eq.symm.subset)
  have hd : (a '' Ioo s t) ∩ (range (C.arc false) ∩ range (C.arc true)) = ∅ := by
    rw [C.inter_eq]
    exact eq_empty_of_forall_notMem (by
      rintro z ⟨⟨v, hv, rfl⟩, hz⟩
      exact haway v hv hz)
  have hc : IsPreconnected (Ioo s t) := isPreconnected_Ioo
  have hconn := hc.image a a.continuous.continuousOn
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hconn _ _
      (isCompact_range (C.arc false).continuous).isClosed
      (isCompact_range (C.arc true).continuous).isClosed hsub hd with h | h
  · refine ⟨false, ?_⟩
    rw [Path.range_subpath_of_le a s t hst.le, ← closure_Ioo hst.ne]
    exact (image_closure_subset_closure_image a.continuous).trans
      (closure_minimal h (isCompact_range (C.arc false).continuous).isClosed)
  · refine ⟨true, ?_⟩
    rw [Path.range_subpath_of_le a s t hst.le, ← closure_Ioo hst.ne]
    exact (image_closure_subset_closure_image a.continuous).trans
      (closure_minimal h (isCompact_range (C.arc true).continuous).isClosed)

private theorem range_eq_two_spans {l r : ℂ} (a : Path l r)
    {u : unitInterval} (hu₀ : 0 < u) (hu₁ : u < 1) :
    range (a.subpath 0 u) ∪ range (a.subpath u 1) = range a := by
  rw [Path.range_subpath_of_le a 0 u hu₀.le, Path.range_subpath_of_le a u 1 hu₁.le,
    ← image_union]
  apply Subset.antisymm (image_subset_range _ _)
  rintro z ⟨v, rfl⟩
  rcases le_total v u with h | h
  · exact ⟨v, Or.inl ⟨v.property.1, h⟩, rfl⟩
  · exact ⟨v, Or.inr ⟨h, v.property.2⟩, rfl⟩

private theorem no_inside_at_bank_start {l r x y : ℂ} (a : Path l r) (c : Path x y)
    (hai : Function.Injective a) (hci : Function.Injective c) (hac : range a ⊆ range c)
    {u : unitInterval} (hu₀ : 0 < u) (hu₁ : u < 1) (hx : a u = x) : False := by
  let E : unitInterval ≃ₜ range c := (c.continuous.isClosedEmbedding hci).isEmbedding.toHomeomorph
  let f (v : unitInterval) : ℝ := (E.symm ⟨a v, hac (mem_range_self v)⟩ : unitInterval)
  have hf : Continuous f :=
    continuous_subtypeVal.comp (E.symm.continuous.comp (a.continuous.subtype_mk _))
  have hfi : Function.Injective f := fun v w h =>
    hai (congrArg Subtype.val (E.symm.injective (Subtype.ext h)))
  have hf₀ (v : unitInterval) : 0 ≤ f v :=
    (E.symm ⟨a v, hac (mem_range_self v)⟩).property.1
  have hu : f u = 0 := by
    change (E.symm (⟨a u, hac (mem_range_self u)⟩ : range c) : ℝ) = 0
    have he : E 0 = (⟨a u, hac (mem_range_self u)⟩ : range c) :=
      Subtype.ext (c.source.trans hx.symm)
    rw [← he, E.symm_apply_apply] <;> rfl
  have hl : 0 < f 0 := by
    refine lt_of_le_of_ne (hf₀ 0) (fun h => ?_)
    have he : f 0 = f u := h.symm.trans hu.symm
    exact hu₀.ne (hfi he)
  have hr : 0 < f 1 := by
    refine lt_of_le_of_ne (hf₀ 1) (fun h => ?_)
    have he : f u = f 1 := hu.trans h
    exact hu₁.ne (hfi he)
  let v : ℝ := min (f 0) (f 1) / 2
  have hv : 0 < v := half_pos (lt_min hl hr)
  have hv₀ : v ≤ f 0 := (half_lt_self (lt_min hl hr)).le.trans (min_le_left _ _)
  have hv₁ : v ≤ f 1 := (half_lt_self (lt_min hl hr)).le.trans (min_le_right _ _)
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' hu₀.le hf.continuousOn
    (show v ∈ Icc (f u) (f 0) from ⟨hu.symm ▸ hv.le, hv₀⟩)
  obtain ⟨t, ht, hft⟩ := intermediate_value_Icc hu₁.le hf.continuousOn
    (show v ∈ Icc (f u) (f 1) from ⟨hu.symm ▸ hv.le, hv₁⟩)
  have he : s = t := hfi (hfs.trans hft.symm)
  have hsu : s = u := le_antisymm hs.2 (he.symm ▸ ht.1)
  have hs₀ : f s = 0 := (congrArg f hsu).trans hu
  exact hv.ne' (hfs.symm.trans hs₀)

/-- A boundary path that passes through the inner foot and omits the
outer foot divides into the two complementary banks. Both retained
spans include the shared inner foot. -/
theorem split_at_inner_foot {J : Set ℂ} {x y l r : ℂ}
    (C : CuffArcs J x y) (a : Path l r) (hai : Function.Injective a)
    (ha : range a ⊆ J) {u : unitInterval} (hu₀ : 0 < u) (hu₁ : u < 1)
    (hx : a u = x) (hy : y ∉ range a) :
    ∃ i : Bool, range (a.subpath 0 u) ⊆ range (C.arc i) ∧
      range (a.subpath u 1) ⊆ range (C.arc (!i)) := by
  have havoid {v : unitInterval} (hv : v ≠ u) : a v ∉ ({x, y} : Set ℂ) := by
    rintro (h | h)
    · exact hv (hai (h.trans hx.symm))
    · exact hy ⟨v, h⟩
  obtain ⟨i, hi⟩ := span_on_one_bank C a ha hu₀ (fun v hv => havoid hv.2.ne)
  obtain ⟨j, hj⟩ := span_on_one_bank C a ha hu₁ (fun v hv => havoid hv.1.ne')
  have hne : i ≠ j := by
    rintro rfl
    have hsub : range a ⊆ range (C.arc i) :=
      (range_eq_two_spans a hu₀ hu₁).symm.subset.trans (union_subset hi hj)
    exact no_inside_at_bank_start a (C.arc i) hai (C.injective i) hsub hu₀ hu₁ hx
  have hj' : j = !i := by cases i <;> cases j <;> simp_all
  exact ⟨i, hi, hj' ▸ hj⟩

end Bolza.G4AmbientJointDiskRimFootSplit
