/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedTransport
public import Bolza.HyperbolicPants.BoundaryDiskTransport
import all Bolza.HyperbolicPants.RectangleBoundary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsReferenceHalf

open Set Metric Topology Function
open ThinPartFermi (Plane)
open HyperbolicPants.PlanarHalfDisk HyperbolicPants.RectangleBoundary
open HyperbolicPants.RectangleOuterArc HyperbolicPants.BoundaryDiskTransport
open CutMeshEqualityPantsArcAttachment CutMeshEqualityPantsBoundaryArcs CutMeshEqualityPantsMarkedTransport

private def bottom (t : unitInterval) : Plane := (3 - 6 * t.val, 0)

private theorem bottom_range : range bottom = Icc (-3 : ℝ) 3 ×ˢ ({0} : Set ℝ) := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    refine ⟨⟨?_, ?_⟩, mem_singleton _⟩
    · change -3 ≤ 3 - 6 * t.val
      linarith only [t.property.2]
    · change 3 - 6 * t.val ≤ 3
      linarith only [t.property.1]
  · rintro ⟨hx, hy⟩
    refine ⟨⟨(3 - z.1) / 6, by linarith only [hx.2], by linarith only [hx.1]⟩, ?_⟩
    exact Prod.ext (by dsimp [bottom]; ring) (mem_singleton_iff.mp hy).symm

private theorem bottom_frontier (t : unitInterval) : bottom t ∈ frontier rectangle := by
  rw [frontier_iff]
  have ht : bottom t ∈ range bottom := mem_range_self t
  rw [bottom_range] at ht
  exact Or.inl ⟨ht.1, Or.inl (mem_singleton_iff.mp ht.2)⟩

private theorem outer_frontier (t : unitInterval) : outer t ∈ frontier rectangle := by
  rw [frontier_iff]
  rcases (outer_range (outer t)).mp (mem_range_self t) with h | h
  · exact Or.inr h
  · exact Or.inl ⟨h.1, Or.inr h.2⟩

private def bottomArc : Path (⟨bottom 0, bottom_frontier 0⟩ : frontier rectangle)
    ⟨bottom 1, bottom_frontier 1⟩ where
  toFun := fun t => ⟨bottom t, bottom_frontier t⟩
  continuous_toFun := (by unfold bottom; fun_prop : Continuous bottom).subtype_mk _
  source' := rfl
  target' := rfl

private def outerArc : Path (⟨bottom 0, bottom_frontier 0⟩ : frontier rectangle)
    ⟨bottom 1, bottom_frontier 1⟩ where
  toFun := fun t => ⟨outer t, outer_frontier t⟩
  continuous_toFun := outer_continuous.subtype_mk _
  source' := Subtype.ext (by
    change outer 0 = bottom 0
    rw [outer_start]
    norm_num [bottom])
  target' := Subtype.ext (by
    change outer 1 = bottom 1
    rw [outer_finish]
    norm_num [bottom])

private theorem rectangle_arcs_cover : range bottomArc ∪ range outerArc = univ := by
  apply eq_univ_of_forall
  intro p
  rcases (frontier_iff p.val).mp p.property with ⟨hₓ, h₀ | h₃⟩ | hside
  · have hp : p.val ∈ range bottom := by rw [bottom_range]; exact ⟨hₓ, mem_singleton_iff.mpr h₀⟩
    obtain ⟨t, ht⟩ := hp
    exact Or.inl ⟨t, Subtype.ext ht⟩
  · obtain ⟨t, ht⟩ := (outer_range p.val).mpr (Or.inr ⟨hₓ, h₃⟩)
    exact Or.inr ⟨t, Subtype.ext ht⟩
  · obtain ⟨t, ht⟩ := (outer_range p.val).mpr (Or.inl hside)
    exact Or.inr ⟨t, Subtype.ext ht⟩

private theorem rectangle_arcs_meet :
    range bottomArc ∩ range outerArc = {bottomArc 0, bottomArc 1} := by
  ext p
  constructor
  · rintro ⟨⟨s, hs⟩, ⟨t, ht⟩⟩
    have he := congrArg (fun q : frontier rectangle => q.val.2) (ht.trans hs.symm)
    change (outer t).2 = 0 at he
    rcases outer_on_axis he with rfl | rfl
    · exact mem_insert_iff.mpr (Or.inl (ht.symm.trans outerArc.source))
    · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
        (ht.symm.trans outerArc.target)))
  · intro h
    rcases mem_insert_iff.mp h with h | h
    · subst p
      exact ⟨mem_range_self 0, ⟨0, outerArc.source⟩⟩
    · obtain rfl := mem_singleton_iff.mp h
      exact ⟨mem_range_self 1, ⟨1, outerArc.target⟩⟩

/-- A reference half-disk boundary with one marked straight arc
and one parametrized complementary arc. -/
@[no_expose] def rectangleArcs : BoundaryArcs (frontier rectangle) where
  start := bottomArc 0
  finish := bottomArc 1
  marked := bottomArc
  rest := outerArc
  marked_injective := by
    intro s t h
    have he := congrArg (fun q : frontier rectangle => q.val.1) h
    change 3 - 6 * s.val = 3 - 6 * t.val at he
    exact Subtype.ext (by linarith only [he])
  rest_injective := fun _ _ h => outer_injective (congrArg Subtype.val h)
  cover := rectangle_arcs_cover
  meet := rectangle_arcs_meet

theorem rectangleArcs_marked_val (t : unitInterval) :
    (rectangleArcs.marked t).val = (3 - 6 * t.val, 0) := by rfl

/-- Round the reference rectangle and its two marked boundary arcs in
the same ambient coordinates. -/
theorem exists_rectangle_marked_disk :
    ∃ E : rectangle ≃ₜ Disk, ∃ F : frontier rectangle ≃ₜ Rim,
      ∀ p : frontier rectangle, E ⟨p.val, by
        have hp : p.val ∈ closure rectangle := p.property.1
        rwa [rectangle_closed.closure_eq] at hp⟩ = rimPoint (F p) := by
  obtain ⟨e, hD, hR⟩ := rectangle_disk
  let E : rectangle ≃ₜ Disk := (e.image rectangle).trans (Homeomorph.setCongr hD)
  let F : frontier rectangle ≃ₜ Rim := (e.image (frontier rectangle)).trans (Homeomorph.setCongr hR)
  exact ⟨E, F, fun _ => Subtype.ext rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsReferenceHalf
