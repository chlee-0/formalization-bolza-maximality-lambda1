/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Set.Function

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedEdgeIntervals

open Set

/-- Two intervals bracketed by consecutive marks coincide if their
interiors meet. -/
theorem interval_eq_of_interior_overlap {S : Set ℝ} {a b c d t : ℝ}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (h₁ : Disjoint S (Ioo a b)) (h₂ : Disjoint S (Ioo c d))
    (ht₁ : t ∈ Ioo a b) (ht₂ : t ∈ Ioo c d) :
    Icc a b = Icc c d := by
  have hleft : a = c := by
    rcases lt_trichotomy a c with h | h | h
    · exact (Set.disjoint_left.mp h₁ hc ⟨h, ht₂.1.trans ht₁.2⟩).elim
    · exact h
    · exact (Set.disjoint_left.mp h₂ ha ⟨h, ht₁.1.trans ht₂.2⟩).elim
  have hright : b = d := by
    rcases lt_trichotomy b d with h | h | h
    · exact (Set.disjoint_left.mp h₂ hb ⟨ht₂.1.trans ht₁.2, h⟩).elim
    · exact h
    · exact (Set.disjoint_left.mp h₁ hd ⟨ht₁.1.trans ht₂.2, h⟩).elim
  rw [hleft, hright]

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

private theorem projected_interval {L W : Set E} (hL : Convex ℝ L)
    {f : E →ᵃ[ℝ] ℝ} (hf : InjOn f L) {p q : E}
    (hp : p ∈ W ∩ L) (hq : q ∈ W ∩ L) (hn : p ≠ q)
    (hg : Disjoint W (openSegment ℝ p q)) :
    let lo := min (f p) (f q)
    let hi := max (f p) (f q)
    lo ∈ f '' (W ∩ L) ∧ hi ∈ f '' (W ∩ L) ∧
      Disjoint (f '' (W ∩ L)) (Ioo lo hi) ∧
      Ioo lo hi = f '' openSegment ℝ p q ∧ Icc lo hi = f '' segment ℝ p q := by
  dsimp only
  have hne : f p ≠ f q := fun h => hn (hf hp.2 hq.2 h)
  have hopen : Ioo (min (f p) (f q)) (max (f p) (f q)) = f '' openSegment ℝ p q := by
    rw [image_openSegment, openSegment_eq_Ioo' hne]
  have hclosed : Icc (min (f p) (f q)) (max (f p) (f q)) = f '' segment ℝ p q := by
    rw [image_segment, segment_eq_Icc']
  have hm (r : E) (hr : r ∈ W ∩ L) : f r ∈ f '' (W ∩ L) := mem_image_of_mem f hr
  refine ⟨?_, ?_, ?_, hopen, hclosed⟩
  · rcases le_total (f p) (f q) with h | h
    · rw [min_eq_left h]
      exact hm p hp
    · rw [min_eq_right h]
      exact hm q hq
  · rcases le_total (f p) (f q) with h | h
    · rw [max_eq_right h]
      exact hm q hq
    · rw [max_eq_left h]
      exact hm p hp
  · rw [hopen]
    apply Set.disjoint_left.mpr
    intro t ht₁ ht₂
    obtain ⟨r, hr, he⟩ := ht₁
    obtain ⟨s, hs, hs'⟩ := ht₂
    have hsL := hL.segment_subset hp.2 hq.2 (openSegment_subset_segment ℝ p q hs)
    have hrs := hf hr.2 hsL (he.trans hs'.symm)
    exact Set.disjoint_left.mp hg (hrs ▸ hr.1) hs

/-- Project edges in a common convex line onto a real coordinate. Shared
marks identify any two edges whose relative interiors meet. -/
theorem segment_eq_of_marked_overlap {L W : Set E} (hL : Convex ℝ L)
    {f : E →ᵃ[ℝ] ℝ} (hf : InjOn f L) {p q r s t : E}
    (hp : p ∈ W ∩ L) (hq : q ∈ W ∩ L) (hr : r ∈ W ∩ L) (hs : s ∈ W ∩ L)
    (hpq : p ≠ q) (hrs : r ≠ s)
    (hg₁ : Disjoint W (openSegment ℝ p q)) (hg₂ : Disjoint W (openSegment ℝ r s))
    (ht₁ : t ∈ openSegment ℝ p q) (ht₂ : t ∈ openSegment ℝ r s) :
    segment ℝ p q = segment ℝ r s := by
  obtain ⟨ha, hb, h₁, ho₁, hc₁⟩ := projected_interval hL hf hp hq hpq hg₁
  obtain ⟨hc, hd, h₂, ho₂, hc₂⟩ := projected_interval hL hf hr hs hrs hg₂
  have htt₁ := ho₁.symm ▸ mem_image_of_mem f ht₁
  have htt₂ := ho₂.symm ▸ mem_image_of_mem f ht₂
  have he := interval_eq_of_interior_overlap ha hb hc hd h₁ h₂ htt₁ htt₂
  apply (hf.image_eq_image_iff (hL.segment_subset hp.2 hq.2) (hL.segment_subset hr.2 hs.2)).mp
  exact hc₁.symm.trans (he.trans hc₂)

end Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedEdgeIntervals
