/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSubedgeTransport
import Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceGeometry
import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotParameter

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotLabels

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshPolygonMarks CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeChildSide CutMeshEqualityPantsNativeEdgeSupport
open CutMeshEqualityPantsNativeEdgeRefinement CutMeshEqualityPantsNativeFineFan
open CutMeshEqualityPantsNativeRefinedVertex CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeSlotRefinement CutMeshEqualityPantsRefinedFanSlots
open CutMeshEqualityPantsRefinedDeckSpokes CutMeshEqualityPantsRefinedSlotDeck
open CutMeshEqualityPantsRefinedSubedgeTransport
open CutMeshExistPieceGeometry CutMeshExistPieceLabels CutMeshExistSlotParameter
open CutTopologyCuffAxes CutTopologyCuffCylinder
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem refined_subedge_open_subset_slot (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (n : ℕ) {a b : ℍ}
    (h : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1))) :
    openSpoke a b ⊆ openFaceSlot P q i := by
  obtain ⟨S, hS, he⟩ := refined_fan_slot_is_descendant_edge P q i n h
  have hd := CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2
  obtain ⟨hl, hr⟩ := edge_vertices (fan_slot_edge P q i)
  intro w hw
  have hm := openSpoke_subset_spoke a b hw
  rw [openFaceSlot_eq_sdiff P q i]
  refine ⟨refined_slot_spoke_subset P q i n h hm, ?_⟩
  have hv (hw' : w ∈ CutMeshEqualityPantsNativeHeight.vertexSet (fanTriangle P q)) : False :=
    vertex_not_mem_open_edge S (NativeTriangle.descendant_det_ne hd hS)
      (descendant_parent_vertex n hd hS hw' (edge_spoke_subset_region he hm)) he hw
  intro hEnds
  rcases mem_insert_iff.mp hEnds with hleft | hright
  · exact hv (hleft.symm ▸ hl)
  · exact hv ((mem_singleton_iff.mp hright).symm ▸ hr)

theorem native_slot_fibre_open_closed (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) {u v : faceDomain P q}
    (hu : u.val ∈ openFaceSlot P q i) (hv : v.val ∈ faceSlot P q i)
    (h : closedFaceMap P q u = closedFaceMap P q v) : u.val = v.val := by
  obtain ⟨t, ht⟩ := (slotChart P q i).surjective
    ⟨u.val, ((openFaceSlot_eq_sdiff P q i).le hu).1⟩
  obtain ⟨s, hs⟩ := (slotChart P q i).surjective ⟨v.val, hv⟩
  have hut : (slotChart P q i t).val = u.val := congrArg Subtype.val ht
  have hvs : (slotChart P q i s).val = v.val := congrArg Subtype.val hs
  let p : PieceSlot P (P.component q.1) := (⟨q, rfl⟩, i)
  have hcut : pieceSlotMap P p t = pieceSlotMap P p s := by
    apply Subtype.ext
    change closedFaceMap P q (slotPoint P q i t) = closedFaceMap P q (slotPoint P q i s)
    have ht' : slotPoint P q i t = u := Subtype.ext hut
    have hs' : slotPoint P q i s = v := Subtype.ext hvs
    rwa [ht', hs']
  have hts := pieceSlot_open_fiber P p ((slotChart_open P q i t).mp (hut.symm ▸ hu)) s hcut
  exact hut.symm.trans ((congrArg (fun w => (slotChart P q i w).val) hts).trans hvs)

/-- Prescribed native subedge pairs in one slot whose open cut image
contains the specified point. -/
def slotSubedgeLabelsAt (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (n : ℕ) (y : X.carrier) : Set (Sym2 ℍ) :=
  {e | e ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)) ∧
    ∃ a b : ℍ, s(a, b) = e ∧ y ∈ closedFaceMap P q '' (Subtype.val ⁻¹' openSpoke a b)}

theorem existsUnique_subedge_in_matching_slot (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {i j : Fin 3} {u : faceDomain P q} {a b : ℍ}
    (ha : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)))
    (hu : u.val ∈ openSpoke a b) (h : openSlotImage P r j = openSlotImage P q i) :
    ∃! e, e ∈ slotSubedgeLabelsAt P r j n (closedFaceMap P q u) := by
  have hui := refined_subedge_open_subset_slot P q i n ha hu
  have hy : closedFaceMap P q u ∈ openSlotImage P r j := h.symm.le ⟨u, hui, rfl⟩
  obtain ⟨v, hv, he⟩ := hy
  obtain ⟨g, hpoint, ho, hc, _⟩ := matched_slot_deck P hui hv he.symm
  obtain ⟨hpair, _, hopen⟩ := deck_image_of_refined_subedge P n g ho hc ha
  let G : ℍ ≃ᵢ ℍ := g
  have hvo : v.val ∈ openSpoke (G a) (G b) := hopen.le ⟨u.val, hu, hpoint⟩
  refine ⟨s(G a, G b), ⟨hpair, G a, G b, rfl, v, hvo, he⟩, ?_⟩
  rintro l ⟨hl, d, e, rfl, w, hw, hcut⟩
  have hwj := refined_subedge_open_subset_slot P r j n hl hw
  have hh := native_slot_fibre_open_closed P r j hwj ((openFaceSlot_eq_sdiff P r j).le hv).1
    (hcut.trans he.symm)
  exact slot_subedges_eq_of_open_contact P r j n hl hpair (hh ▸ hw) hvo

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotLabels
