/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedDiskAttach
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsReferenceHalf
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsAttachmentRim

open Set Metric Topology Function
open ThinPartFermi (Plane)
open HyperbolicPants.PlanarHalfDisk HyperbolicPants.RectangleOuterArc
open CutMeshEqualityPantsArcAttachment CutMeshEqualityPantsMarkedTransport
open CutMeshEqualityPantsHalfDiskScale CutMeshEqualityPantsReferenceHalf
open CutMeshEqualityPantsBoundaryArcs CutMeshEqualityPantsRoundRim CutMeshEqualityPantsMarkedDiskAttach

private theorem front_in_rect : frontier rectangle ⊆ rectangle :=
  fun p hp => by
    have h : p ∈ closure rectangle := hp.1
    rwa [HyperbolicPants.BoundaryDiskTransport.rectangle_closed.closure_eq] at h

private theorem outer_preimage (z : Upper) (hz : z.val.val ∈ sphere (0 : Plane) 1) :
    ∃ t : unitInterval, inclusion front_in_rect (rectangleArcs.rest t) = rectangleUpper.symm z := by
  let x := rectangleUpper.symm z
  have hx : x.val ∈ rectangle := x.property
  have hv : x.val = (3 * z.val.val.1, 3 * z.val.val.2) := upper_rectangle_val z
  have hs := mem_sphere_zero_iff_norm.mp hz
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg z.property] at hs
  have ho : x.val ∈ range outer := by
    apply (outer_range _).mpr
    rcases le_total z.val.val.2 (|z.val.val.1|) with hm | hm
    · left
      refine ⟨?_, hx.2⟩
      rw [max_eq_left hm] at hs
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hs with h | h
      · right
        rw [hv]
        change 3 * z.val.val.1 = 3
        linarith only [h]
      · left
        rw [hv]
        change 3 * z.val.val.1 = -3
        linarith only [h]
    · right
      refine ⟨hx.1, ?_⟩
      rw [max_eq_right hm] at hs
      rw [hv]
      change 3 * z.val.val.2 = 3
      linarith only [hs]
  obtain ⟨t, ht⟩ := ho
  exact ⟨t, Subtype.ext ht⟩

private def carryArcs {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    (F : S ≃ₜ T) (B : BoundaryArcs S) : BoundaryArcs T where
  start := F B.start
  finish := F B.finish
  marked := B.marked.map F.continuous
  rest := B.rest.map F.continuous
  marked_injective := F.injective.comp B.marked_injective
  rest_injective := F.injective.comp B.rest_injective
  cover := by
    change range (F ∘ B.marked) ∪ range (F ∘ B.rest) = univ
    rw [range_comp, range_comp, ← image_union, B.cover, image_univ, F.surjective.range_eq]
  meet := by
    change range (F ∘ B.marked) ∩ range (F ∘ B.rest) = {F B.start, F B.finish}
    rw [range_comp, range_comp, ← image_inter F.injective, B.meet, Set.image_pair]

variable {A : Type} [TopologicalSpace A]

theorem exists_upper_exact_rim (d : A ≃ₜ Disk) {x y : Rim} (a : Path x y) (ha : Injective a) :
    ∃ (U : A ≃ₜ Upper) (r : Path x y), Injective r ∧
      range a ∪ range r = univ ∧ range a ∩ range r = {x, y} ∧
      (∀ t, (U (markedPoint d a t)).val.val = (1 - 2 * t.val, 0)) ∧
      ∀ z : A, (U z).val.val ∈ sphere (0 : Plane) 1 ↔ z ∈ range (markedPoint d r) := by
  obtain ⟨r, hri, hcover, hmeet⟩ := exists_complementary_rim_arc a ha
  let S : BoundaryArcs Rim := ⟨x, y, a, r, ha, hri, hcover, hmeet⟩
  obtain ⟨G, F, hGF⟩ := exists_rectangle_marked_disk
  obtain ⟨E, hE, hR⟩ := exists_marked_transport d G S (carryArcs F rectangleArcs)
  have hleft (t : unitInterval) :
      E (markedPoint d a t) = inclusion front_in_rect (rectangleArcs.marked t) := by
    apply G.injective
    have h := congrArg G (hE t)
    change G (E (markedPoint d a t)) = G (G.symm (rimPoint (F (rectangleArcs.marked t)))) at h
    rw [G.apply_symm_apply] at h
    exact h.trans (hGF _).symm
  have hright (t : unitInterval) :
      E (markedPoint d r t) = inclusion front_in_rect (rectangleArcs.rest t) := by
    apply G.injective
    have h := congrArg G (hR t)
    change G (E (markedPoint d r t)) = G (G.symm (rimPoint (F (rectangleArcs.rest t)))) at h
    rw [G.apply_symm_apply] at h
    exact h.trans (hGF _).symm
  refine ⟨E.trans rectangleUpper, r, hri, hcover, hmeet, ?_, ?_⟩
  · intro t
    change (rectangleUpper (E (markedPoint d a t))).val.val = _
    rw [hleft, rectangleUpper_val]
    have hp := rectangleArcs_marked_val t
    change ((rectangleArcs.marked t).val.1 / 3, (rectangleArcs.marked t).val.2 / 3) = _
    rw [hp]
    exact Prod.ext (by dsimp; ring) (by simp)
  · intro z
    change (rectangleUpper (E z)).val.val ∈ sphere (0 : Plane) 1 ↔ _
    constructor
    · intro hz
      obtain ⟨t, ht⟩ := outer_preimage (rectangleUpper (E z)) hz
      rw [rectangleUpper.symm_apply_apply] at ht
      exact ⟨t, E.injective ((hright t).trans ht)⟩
    · rintro ⟨t, rfl⟩
      exact rectangle_rest_on_outer_rim t _ (congrArg Subtype.val (hright t))

theorem exists_attachment_exact_rim {I B : Type} [TopologicalSpace I] [TopologicalSpace B]
    [CompactSpace A] [CompactSpace B] (u : I ≃ₜ unitInterval) (d : A ≃ₜ Disk) (g : B ≃ₜ Disk)
    {x y z w : Rim} (a : Path x y) (b : Path z w) (ha : Injective a) (hb : Injective b)
    (a₀ : I → A) (b₀ : I → B)
    (hA : ∀ t, a₀ t = markedPoint d a (u t)) (hB : ∀ t, b₀ t = markedPoint g b (u t)) :
    ∃ (H : ArcAttachment a₀ b₀ ≃ₜ Disk) (r : Path x y) (s : Path z w),
      Injective r ∧ Injective s ∧
      range a ∪ range r = univ ∧ range a ∩ range r = {x, y} ∧
      range b ∪ range s = univ ∧ range b ∩ range s = {z, w} ∧
      Injective (leftPoint a₀ b₀) ∧ Injective (rightPoint a₀ b₀) ∧
      (∀ x₀ : A, (H (leftPoint a₀ b₀ x₀)).val ∈ sphere (0 : Plane) 1 ↔
        x₀ ∈ range (markedPoint d r)) ∧
      (∀ y₀ : B, (H (rightPoint a₀ b₀ y₀)).val ∈ sphere (0 : Plane) 1 ↔
        y₀ ∈ range (markedPoint g s)) := by
  obtain ⟨U, r, hir, hcover, hmeet, hU, hr⟩ := exists_upper_exact_rim d a ha
  obtain ⟨V, s, his, hcover', hmeet', hV, hs⟩ := exists_upper_exact_rim g b hb
  let L := V.trans upperLower
  have hL (t : unitInterval) : (L (markedPoint g b t)).val.val = (1 - 2 * t.val, 0) := by
    change (upperLower (V (markedPoint g b t))).val.val = _
    rw [upperLower_val, hV]
    simp
  have hmatch (t : I) : (U (a₀ t)).val = (L (b₀ t)).val := by
    rw [hA, hB]
    exact Subtype.ext ((hU (u t)).trans (hL (u t)).symm)
  have hdiam (v : Disk) (hv : v.val.2 = 0) : ∃ t : I, (U (a₀ t)).val = v := by
    have hh : ‖v.val‖ ≤ 1 := mem_closedBall_zero_iff.mp v.property
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hh
    let t : unitInterval := ⟨(1 - v.val.1) / 2, by linarith [hh.1.2], by linarith [hh.1.1]⟩
    refine ⟨u.symm t, Subtype.ext ?_⟩
    rw [hA, u.apply_symm_apply, hU]
    exact Prod.ext (by dsimp [t]; ring) hv.symm
  obtain ⟨H, hH, hH'⟩ := exists_arc_attachment_disk _ _ U L hmatch hdiam
  refine ⟨H, r, s, hir, his, hcover, hmeet, hcover', hmeet', ?_, ?_, ?_, ?_⟩
  · intro x₀ x₁ h
    have hv := congrArg H h
    rw [hH, hH] at hv
    exact U.injective (Subtype.ext hv)
  · intro y₀ y₁ h
    have hv := congrArg H h
    rw [hH', hH'] at hv
    exact L.injective (Subtype.ext hv)
  · intro x₀
    rw [hH]
    exact hr x₀
  · intro y₀
    rw [hH']
    change (upperLower (V y₀)).val.val ∈ sphere (0 : Plane) 1 ↔ _
    rw [upperLower_val, mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg]
    simpa only [mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs] using hs y₀

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsAttachmentRim
