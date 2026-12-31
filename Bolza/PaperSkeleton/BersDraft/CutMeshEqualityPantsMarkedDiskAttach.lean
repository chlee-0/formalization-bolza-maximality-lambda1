/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsHalfDiskScale
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRoundRim
import Mathlib.Data.Set.Image
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedDiskAttach

open Set Metric Topology Function
open ThinPartFermi (Plane)
open HyperbolicPants.PlanarHalfDisk HyperbolicPants.BoundaryDiskTransport
open CutMeshEqualityPantsBoundaryArcs CutMeshEqualityPantsArcAttachment
open CutMeshEqualityPantsMarkedTransport CutMeshEqualityPantsRoundRim
open CutMeshEqualityPantsReferenceHalf CutMeshEqualityPantsHalfDiskScale

private def mapArcs {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (B : BoundaryArcs X) : BoundaryArcs Y where
  start := e B.start
  finish := e B.finish
  marked := B.marked.map e.continuous
  rest := B.rest.map e.continuous
  marked_injective := e.injective.comp B.marked_injective
  rest_injective := e.injective.comp B.rest_injective
  cover := by
    change range (e ∘ B.marked) ∪ range (e ∘ B.rest) = univ
    rw [range_comp, range_comp, ← image_union, B.cover, image_univ, e.surjective.range_eq]
  meet := by
    change range (e ∘ B.marked) ∩ range (e ∘ B.rest) = {e B.start, e B.finish}
    rw [range_comp, range_comp, ← image_inter e.injective, B.meet, Set.image_pair]

private theorem frontier_rectangle_subset : frontier rectangle ⊆ rectangle := by
  intro p hp
  have hclosure : p ∈ closure rectangle := hp.1
  rwa [rectangle_closed.closure_eq] at hclosure

variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]

def markedPoint (d : A ≃ₜ Disk) {x y : Rim} (a : Path x y) (t : unitInterval) : A :=
  d.symm (rimPoint (a t))

/-- Normalize an arbitrary embedded attaching arc on the rim of a disk.
The prescribed parameter is carried to the affine diameter parameter. -/
theorem exists_upper_attachment_chart (d : A ≃ₜ Disk)
    {x y : Rim} (a : Path x y) (ha : Injective a) :
    ∃ (E : A ≃ₜ Upper) (r : Path x y),
      range a ∪ range r = univ ∧ range a ∩ range r = {x, y} ∧
      (∀ t, (E (markedPoint d a t)).val.val = (1 - 2 * t.val, 0)) ∧
      ∀ t, (E (markedPoint d r t)).val.val ∈ sphere (0 : Plane) 1 := by
  obtain ⟨r, hr, hu, hm⟩ := exists_complementary_rim_arc a ha
  let S : BoundaryArcs Rim := ⟨x, y, a, r, ha, hr, hu, hm⟩
  obtain ⟨G, F, hGF⟩ := exists_rectangle_marked_disk
  obtain ⟨E, hE, hRest⟩ := exists_marked_transport d G S (mapArcs F rectangleArcs)
  let H := E.trans rectangleUpper
  refine ⟨H, r, hu, hm, ?_, ?_⟩
  · intro t
    let z := rectangleArcs.marked t
    have hz : E (markedPoint d a t) = inclusion frontier_rectangle_subset z := by
      apply G.injective
      have h := congrArg G (hE t)
      change G (E (markedPoint d a t)) = G (G.symm (rimPoint (F z))) at h
      rw [G.apply_symm_apply] at h
      exact h.trans (hGF z).symm
    change (rectangleUpper (E (markedPoint d a t))).val.val = _
    rw [hz, rectangleUpper_val]
    have hp : z.val = (3 - 6 * t.val, 0) := rectangleArcs_marked_val t
    change (z.val.1 / 3, z.val.2 / 3) = _
    rw [hp]
    exact Prod.ext (by dsimp; ring) (by simp)
  · intro t
    have h := congrArg G (hRest t)
    change G (E (markedPoint d r t)) = G (G.symm (rimPoint (F (rectangleArcs.rest t)))) at h
    rw [G.apply_symm_apply] at h
    have he := G.injective (h.trans (hGF (rectangleArcs.rest t)).symm)
    exact rectangle_rest_on_outer_rim t (E (markedPoint d r t))
      (congrArg (fun p : rectangle => p.val) he)

theorem exists_lower_attachment_chart (d : A ≃ₜ Disk)
    {x y : Rim} (a : Path x y) (ha : Injective a) :
    ∃ (E : A ≃ₜ Lower) (r : Path x y),
      range a ∪ range r = univ ∧ range a ∩ range r = {x, y} ∧
      (∀ t, (E (markedPoint d a t)).val.val = (1 - 2 * t.val, 0)) ∧
      ∀ t, (E (markedPoint d r t)).val.val ∈ sphere (0 : Plane) 1 := by
  obtain ⟨U, r, hcover, hmeet, hU, hr⟩ := exists_upper_attachment_chart d a ha
  refine ⟨U.trans upperLower, r, hcover, hmeet, ?_, ?_⟩
  · intro t
    change (upperLower (U (markedPoint d a t))).val.val = _
    rw [upperLower_val, hU]
    simp
  · intro t
    change (upperLower (U (markedPoint d r t))).val.val ∈ sphere (0 : Plane) 1
    rw [upperLower_val, mem_sphere_zero_iff_norm, Prod.norm_def, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_neg]
    simpa only [Prod.norm_def, Real.norm_eq_abs] using mem_sphere_zero_iff_norm.mp (hr t)

/-- Gluing disks along any two marked embedded rim arcs with the given
matching parameter yields a closed disk. On the seam the new map has
the explicit affine diameter parameter. -/
theorem exists_marked_disk_attachment [CompactSpace A] [CompactSpace B]
    (e : A ≃ₜ Disk) (g : B ≃ₜ Disk)
    {x y z w : Rim} (a : Path x y) (b : Path z w) (ha : Injective a) (hb : Injective b) :
    ∃ (H : ArcAttachment (markedPoint e a) (markedPoint g b) ≃ₜ Disk)
      (r : Path x y) (s : Path z w),
      range a ∪ range r = univ ∧ range a ∩ range r = {x, y} ∧
      range b ∪ range s = univ ∧ range b ∩ range s = {z, w} ∧
      (∀ t, (H (leftPoint (markedPoint e a) (markedPoint g b) (markedPoint e a t))).val =
        (1 - 2 * t.val, 0)) ∧
      (∀ t, (H (leftPoint (markedPoint e a) (markedPoint g b) (markedPoint e r t))).val ∈
        sphere (0 : Plane) 1) ∧
      ∀ t, (H (rightPoint (markedPoint e a) (markedPoint g b) (markedPoint g s t))).val ∈
        sphere (0 : Plane) 1 := by
  obtain ⟨U, r, hUr, hUa, hU, hr⟩ := exists_upper_attachment_chart e a ha
  obtain ⟨L, s, hLs, hLb, hL, hs⟩ := exists_lower_attachment_chart g b hb
  have hmatch (t : unitInterval) :
      (U (markedPoint e a t)).val = (L (markedPoint g b t)).val :=
    Subtype.ext ((hU t).trans (hL t).symm)
  have hdiam (q : Disk) (hq : q.val.2 = 0) : ∃ t, (U (markedPoint e a t)).val = q := by
    have hh : ‖q.val‖ ≤ 1 := mem_closedBall_zero_iff.mp q.property
    rw [Prod.norm_def, max_le_iff, Real.norm_eq_abs, abs_le] at hh
    let t : unitInterval := ⟨(1 - q.val.1) / 2, by linarith [hh.1.2], by linarith [hh.1.1]⟩
    refine ⟨t, Subtype.ext ?_⟩
    rw [hU]
    exact Prod.ext (by dsimp [t]; ring) hq.symm
  obtain ⟨H, hH, hH'⟩ := exists_arc_attachment_disk _ _ U L hmatch hdiam
  refine ⟨H, r, s, hUr, hUa, hLs, hLb,
    fun t => (congrArg Subtype.val (hH (markedPoint e a t))).trans (hU t), ?_, ?_⟩
  · intro t
    rw [hH]
    exact hr t
  · intro t
    rw [hH']
    exact hs t

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedDiskAttach
