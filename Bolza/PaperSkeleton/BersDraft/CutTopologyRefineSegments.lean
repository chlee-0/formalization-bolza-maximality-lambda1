/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Finite.Lemmas
import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedIntervals

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyRefineSegments

open Set CutTopologyMarkedIntervals

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A nondegenerate segment can be split at any finite collection of shared
marks containing its endpoints. Each new relative interior avoids all marks. -/
theorem exists_bracket_in_segment (V : Set E) (hV : V.Finite) {p q w : E}
    (hp : p ∈ V) (hq : q ∈ V) (hpq : p ≠ q) (hw : w ∈ segment ℝ p q) :
    ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ w ∈ segment ℝ u v ∧
      segment ℝ u v ⊆ segment ℝ p q ∧ Disjoint V (openSegment ℝ u v) := by
  let f : ℝ →ᵃ[ℝ] E := AffineMap.lineMap p q
  have hf : Function.Injective f := AffineMap.lineMap_injective ℝ hpq
  let S := Icc (0 : ℝ) 1 ∩ f ⁻¹' V
  have hS : S.Finite := (hV.preimage hf.injOn).subset inter_subset_right
  have h0 : 0 ∈ S := by
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_⟩
    change f 0 ∈ V
    simpa [f] using hp
  have h1 : 1 ∈ S := by
    refine ⟨⟨zero_le_one, le_rfl⟩, ?_⟩
    change f 1 ∈ V
    simpa [f] using hq
  have hseg : segment ℝ p q = f '' Icc 0 1 := segment_eq_image_lineMap ℝ p q
  obtain ⟨t, ht, rfl⟩ := hseg ▸ hw
  obtain ⟨a, ha, b, hb, hab, ht', hgap⟩ :=
    exists_consecutive_bracket S hS h0 h1 zero_lt_one ht
  have hclosed : segment ℝ (f a) (f b) = f '' Icc a b := by
    rw [← segment_eq_Icc hab.le, image_segment]
  have hopen : openSegment ℝ (f a) (f b) = f '' Ioo a b := by
    rw [← openSegment_eq_Ioo hab, image_openSegment]
  refine ⟨f a, ha.2, f b, hb.2, hf.ne hab.ne, ?_, ?_, ?_⟩
  · rw [hclosed]
    exact mem_image_of_mem f ht'
  · rw [hclosed, hseg]
    exact image_mono (Icc_subset_Icc ha.1.1 hb.1.2)
  · rw [hopen]
    apply Set.disjoint_left.mpr
    rintro _ hy ⟨s, hs, rfl⟩
    exact Set.disjoint_left.mp hgap ⟨⟨ha.1.1.trans hs.1.le, hs.2.le.trans hb.1.2⟩, hy⟩ hs

/-- The refinement uses a single set of vertices for the original points,
all original endpoints and any additionally prescribed marks. -/
theorem exists_shared_mark_refinement {K V M : Set E} {B : Set (E × E)}
    (hV : V.Finite) (hB : B.Finite) (hM : M.Finite) (hMK : M ⊆ K)
    (hK : K = V ∪ ⋃ b : B, segment ℝ b.val.1 b.val.2) :
    ∃ (W : Set E) (R : Set (E × E)), W.Finite ∧ R.Finite ∧ M ⊆ W ∧
      K = W ∪ (⋃ e : R, segment ℝ e.val.1 e.val.2) ∧
      ∀ e ∈ R, e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ≠ e.2 ∧
        Disjoint W (openSegment ℝ e.1 e.2) ∧
        ∃ b ∈ B, segment ℝ e.1 e.2 ⊆ segment ℝ b.1 b.2 := by
  let W := (V ∪ M) ∪ (Prod.fst '' B ∪ Prod.snd '' B)
  let R : Set (E × E) := {e | e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ≠ e.2 ∧
    Disjoint W (openSegment ℝ e.1 e.2) ∧
    ∃ b ∈ B, segment ℝ e.1 e.2 ⊆ segment ℝ b.1 b.2}
  have hW : W.Finite := (hV.union hM).union ((hB.image Prod.fst).union (hB.image Prod.snd))
  have hR : R.Finite := (hW.prod hW).subset fun _ he => ⟨he.1, he.2.1⟩
  have hVK : V ⊆ K := by
    rw [hK]
    exact subset_union_left
  have hBK (b : B) : segment ℝ b.val.1 b.val.2 ⊆ K := by
    rw [hK]
    intro w hw
    exact Or.inr (mem_iUnion.mpr ⟨b, hw⟩)
  refine ⟨W, R, hW, hR, fun _ hm => Or.inl (Or.inr hm), Set.Subset.antisymm ?_ ?_,
    fun _ he => he⟩
  · intro w hw
    have hw' : w ∈ V ∪ ⋃ b : B, segment ℝ b.val.1 b.val.2 := hK ▸ hw
    rcases hw' with hwV | hwB
    · exact Or.inl (Or.inl (Or.inl hwV))
    · obtain ⟨b, hb⟩ := mem_iUnion.mp hwB
      have hp : b.val.1 ∈ W := Or.inr (Or.inl (mem_image_of_mem Prod.fst b.property))
      have hq : b.val.2 ∈ W := Or.inr (Or.inr (mem_image_of_mem Prod.snd b.property))
      by_cases h : b.val.1 = b.val.2
      · rw [← h, segment_same, mem_singleton_iff] at hb
        exact Or.inl (hb.symm ▸ hp)
      · obtain ⟨u, hu, v, hv, hn, hm, hs, hd⟩ := exists_bracket_in_segment W hW hp hq h hb
        exact Or.inr (mem_iUnion.mpr ⟨⟨(u, v), hu, hv, hn, hd, b.val, b.property, hs⟩, hm⟩)
  · intro w hw
    rcases hw with ((hwV | hwM) | (hwL | hwR)) | hwE
    · exact hVK hwV
    · exact hMK hwM
    · obtain ⟨b, hb, rfl⟩ := hwL
      exact hBK ⟨b, hb⟩ (left_mem_segment ℝ _ _)
    · obtain ⟨b, hb, rfl⟩ := hwR
      exact hBK ⟨b, hb⟩ (right_mem_segment ℝ _ _)
    · obtain ⟨e, he⟩ := mem_iUnion.mp hwE
      obtain ⟨b, hb, hsub⟩ := e.property.2.2.2.2
      exact hBK ⟨b, hb⟩ (hsub he)

end Bolza.PaperSkeleton.BersDraft.CutTopologyRefineSegments
