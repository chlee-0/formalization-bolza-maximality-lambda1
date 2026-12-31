/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSubedgeTransport

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotFibre

open Set Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeEdgeRefinement CutMeshEqualityPantsNativeEdgeSupport
open CutMeshEqualityPantsRefinedDeckSpokes CutMeshEqualityPantsRefinedSlotDeck
open CutMeshEqualityPantsRefinedSubedgeTransport
open CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- Open subedges of matched slots that meet in the cut carry the
same attaching map in deck-related closed coordinates. -/
theorem matching_refined_subedge_deck (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {i j : Fin 3} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openFaceSlot P q i) (hv : v.val ∈ openFaceSlot P r j)
    (h : closedFaceMap P q u = closedFaceMap P r v)
    {a b d e : ℍ}
    (ha : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)))
    (hb : s(d, e) ∈ edgePairs n (faceCorner P r j) (faceCorner P r (j + 1)))
    (hau : u.val ∈ openSpoke a b) (hbv : v.val ∈ openSpoke d e) :
    ∃ g : X.group, s((g : ℍ ≃ᵢ ℍ) a, (g : ℍ ≃ᵢ ℍ) b) = s(d, e) ∧
      (g : ℍ ≃ᵢ ℍ) '' spoke a b = spoke d e ∧
      (g : ℍ ≃ᵢ ℍ) '' openSpoke a b = openSpoke d e ∧
      ∀ (w : faceDomain P q) (z : faceDomain P r),
        w.val ∈ spoke a b → (g : ℍ ≃ᵢ ℍ) w.val = z.val →
          closedFaceMap P q w = closedFaceMap P r z := by
  obtain ⟨g, hpoint, ho, hc, hcut⟩ := matched_slot_deck P hu hv h
  obtain ⟨hpair, hclosed, hopen⟩ := deck_image_of_refined_subedge P n g ho hc ha
  have hm := hopen.le ⟨u.val, hau, hpoint⟩
  have heq := slot_subedges_eq_of_open_contact P r j n hpair hb hm hbv
  refine ⟨g, heq, ?_, hopen.trans (openSpoke_eq_of_pair_eq heq), fun w z hw hz => ?_⟩
  · rcases Sym2.eq_iff.mp heq with ⟨hd, he⟩ | ⟨hd, he⟩
    · exact hclosed.trans (by rw [hd, he])
    · exact hclosed.trans (by rw [hd, he, spoke_symm e d])
  · exact hcut w z (refined_slot_spoke_subset P q i n ha hw) hz

/-- A refined endpoint and an open subedge of matched parent slots
cannot represent the same cut point. -/
theorem matching_refined_vertex_not_on_open_edge (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {i j : Fin 3} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openFaceSlot P q i) (hv : v.val ∈ openFaceSlot P r j)
    {a b d : ℍ}
    (ha : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)))
    (hb : s(v.val, d) ∈ edgePairs n (faceCorner P r j) (faceCorner P r (j + 1)))
    (hau : u.val ∈ openSpoke a b) : closedFaceMap P q u ≠ closedFaceMap P r v := by
  intro h
  obtain ⟨g, hpoint, ho, hc, _⟩ := matched_slot_deck P hu hv h
  obtain ⟨hpair, _, hopen⟩ := deck_image_of_refined_subedge P n g ho hc ha
  exact slot_endpoint_not_mem_open_subedge P r j n hpair hb (hopen.le ⟨u.val, hau, hpoint⟩)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotFibre
