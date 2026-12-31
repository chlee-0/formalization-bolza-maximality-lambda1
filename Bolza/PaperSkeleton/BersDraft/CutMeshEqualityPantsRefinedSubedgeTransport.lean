/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotDeck

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSubedgeTransport

open Set Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeChildSide CutMeshEqualityPantsNativeRefinedIncidence
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeSideConverse
open CutMeshEqualityPantsNativeEdgeRefinement CutMeshEqualityPantsNativeSlotRefinement
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeFineFan
open CutMeshEqualityPantsRefinedDeckSpokes CutMeshEqualityPantsRefinedSlotDeck
open CutMeshEqualityPantsNativeHeight
open CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- A prescribed subedge is nondegenerate because it belongs to an
actual descendant of the nondegenerate fan triangle. -/
theorem refined_slot_pair_ne (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (n : ℕ) {a b : ℍ}
    (ha : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1))) : a ≠ b := by
  obtain ⟨S, hS, h⟩ := refined_fan_slot_is_descendant_edge P q i n ha
  exact edge_end_ne S (NativeTriangle.descendant_det_ne
    (CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2) hS) h

/-- There is exactly one native subedge pair of a slot through a given
open point of its prescribed refinement. -/
theorem slot_subedges_eq_of_open_contact (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (n : ℕ) {a b d e w : ℍ}
    (ha : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)))
    (hb : s(d, e) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)))
    (hw : w ∈ openSpoke a b) (hv : w ∈ openSpoke d e) : s(a, b) = s(d, e) := by
  obtain ⟨S, hS, hs⟩ := refined_fan_slot_is_descendant_edge P q i n ha
  obtain ⟨U, hU, ht⟩ := refined_fan_slot_is_descendant_edge P q i n hb
  exact descendant_edges_eq_of_open_contact n
    (CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2) hS hU hs ht hw hv

theorem slot_endpoint_not_mem_open_subedge (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) (n : ℕ) {a b w z : ℍ}
    (ha : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)))
    (hb : s(w, z) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1))) :
    w ∉ openSpoke a b := by
  obtain ⟨S, hS, hs⟩ := refined_fan_slot_is_descendant_edge P q i n ha
  obtain ⟨U, hU, ht⟩ := refined_fan_slot_is_descendant_edge P q i n hb
  exact descendant_vertex_not_mem_open_edge n
    (CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2) hU hS (edge_vertices ht).1 hs

/-- Transport one prescribed closed subedge by the deck map of two
matched parent slots. The same map transports its open part. -/
theorem deck_image_of_refined_subedge (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {i j : Fin 3} (g : X.group)
    (ho : (g : ℍ ≃ᵢ ℍ) '' openFaceSlot P q i = openFaceSlot P r j)
    (hc : (g : ℍ ≃ᵢ ℍ) '' faceSlot P q i = faceSlot P r j)
    {a b : ℍ} (ha : s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1))) :
    s((g : ℍ ≃ᵢ ℍ) a, (g : ℍ ≃ᵢ ℍ) b) ∈
        edgePairs n (faceCorner P r j) (faceCorner P r (j + 1)) ∧
      (g : ℍ ≃ᵢ ℍ) '' spoke a b = spoke ((g : ℍ ≃ᵢ ℍ) a) ((g : ℍ ≃ᵢ ℍ) b) ∧
      (g : ℍ ≃ᵢ ℍ) '' openSpoke a b = openSpoke ((g : ℍ ≃ᵢ ℍ) a) ((g : ℍ ≃ᵢ ℍ) b) := by
  have hsub := refined_slot_spoke_subset P q i n ha
  have hspoke := deck_spoke_on_slot P g hc (hsub (spoke_left a b)) (hsub (spoke_right a b))
  refine ⟨?_, hspoke, deck_openSpoke_of_spoke_image g (refined_slot_pair_ne P q i n ha) hspoke⟩
  rw [← deck_edgePairs_of_slot_images P g ho hc n]
  exact ⟨s(a, b), ha, Sym2.map_mk _ _ _⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSubedgeTransport
