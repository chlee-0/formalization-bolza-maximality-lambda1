/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Convex
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

@[expose] public section
set_option autoImplicit false

namespace Bolza.G4TorusSidesHalfChart

open Complex Set Metric Topology

private theorem preconnected_pullback {O S : Set ℂ} (hS : IsPreconnected S) (hsub : S ⊆ O) :
    IsPreconnected ((Subtype.val : O → ℂ) ⁻¹' S) := by
  letI innerPreconnected : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp hS
  change IsPreconnected {x : O | x.val ∈ S}
  rw [← Set.range_inclusion hsub]
  exact isPreconnected_range (continuous_inclusion hsub)

private theorem side_inside_of_visit {Y : Type*} [TopologicalSpace Y]
    {A T : Set Y} (hA : IsClosed A) (hT : IsPreconnected T)
    (hdis : Disjoint T (frontier A)) (hvis : (T ∩ interior A).Nonempty) :
    T ⊆ interior A := by
  have hcover : T ⊆ interior A ∪ Aᶜ := by
    intro z hz
    by_cases h : z ∈ A
    · refine Or.inl ?_
      by_contra hn
      have hf : z ∈ frontier A := hA.frontier_eq.symm ▸
        (show z ∈ A \ interior A from ⟨h, hn⟩)
      exact disjoint_left.mp hdis hz hf
    · exact Or.inr h
  exact hT.subset_left_of_subset_union isOpen_interior hA.isOpen_compl
    (disjoint_compl_right.mono_left interior_subset) hcover hvis

/-- If the frontier is flat in an open local chart, one open half of
a smaller round window belongs to the interior of the region. -/
theorem exists_inward_half_chart {Y : Type*} [TopologicalSpace Y] {O : Set ℂ} (hO : IsOpen O)
    (F : O → Y) (hF : IsOpenEmbedding F) {A : Set Y} (hA : IsClosed A) (z : O)
    (hz : F z ∈ closure (interior A))
    (hbank : ∀ w : O, F w ∈ frontier A ↔ w.val.im = 0) :
    ∃ V : Set O, IsOpen V ∧ z ∈ V ∧
      ((∀ w ∈ V, 0 < w.val.im → F w ∈ interior A) ∨
        (∀ w ∈ V, w.val.im < 0 → F w ∈ interior A)) := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp hO z.val z.property
  let V : Set O := (Subtype.val : O → ℂ) ⁻¹' ball z.val r
  have hV : IsOpen V := isOpen_ball.preimage continuous_subtypeVal
  have hzV : z ∈ V := mem_ball_self hr
  obtain ⟨y, ⟨w, hwV, rfl⟩, hwI⟩ := _root_.mem_closure_iff.mp hz
    (F '' V) (hF.isOpenMap _ hV) (mem_image_of_mem F hzV)
  have hw₀ : w.val.im ≠ 0 := fun h => ((hbank w).mpr h).2 hwI
  refine ⟨V, hV, hzV, ?_⟩
  rcases lt_or_gt_of_ne hw₀ with hneg | hpos
  · let S := ball z.val r ∩ {u : ℂ | u.im < 0}
    let T := (Subtype.val : O → ℂ) ⁻¹' S
    have hT : IsPreconnected T := preconnected_pullback
      ((convex_ball _ _).inter (convex_halfSpace_im_lt _)).isPreconnected
      (inter_subset_left.trans hrO)
    have hhit : (F '' T ∩ interior A).Nonempty := ⟨F w, ⟨w, ⟨hwV, hneg⟩, rfl⟩, hwI⟩
    have hd : Disjoint (F '' T) (frontier A) := by
      apply disjoint_left.mpr
      rintro _ ⟨u, hu, rfl⟩ hfront
      exact (show u.val.im < 0 from hu.2).ne ((hbank u).mp hfront)
    have h := side_inside_of_visit hA (hT.image F hF.continuous.continuousOn) hd hhit
    exact Or.inr (fun u hu hneg => h ⟨u, ⟨hu, hneg⟩, rfl⟩)
  · let S := ball z.val r ∩ {u : ℂ | 0 < u.im}
    let T := (Subtype.val : O → ℂ) ⁻¹' S
    have hT : IsPreconnected T := preconnected_pullback
      ((convex_ball _ _).inter (convex_halfSpace_im_gt _)).isPreconnected
      (inter_subset_left.trans hrO)
    have hhit : (F '' T ∩ interior A).Nonempty := ⟨F w, ⟨w, ⟨hwV, hpos⟩, rfl⟩, hwI⟩
    have hd : Disjoint (F '' T) (frontier A) := by
      apply disjoint_left.mpr
      rintro _ ⟨u, hu, rfl⟩ hfront
      exact (show 0 < u.val.im from hu.2).ne' ((hbank u).mp hfront)
    have h := side_inside_of_visit hA (hT.image F hF.continuous.continuousOn) hd hhit
    exact Or.inl (fun u hu hpos => h ⟨u, ⟨hu, hpos⟩, rfl⟩)

end Bolza.G4TorusSidesHalfChart
