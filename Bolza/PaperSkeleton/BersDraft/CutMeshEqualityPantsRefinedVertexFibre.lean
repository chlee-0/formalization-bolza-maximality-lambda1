/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedFanSlots

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedVertexFibre

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshPolygonMarks CutMeshRadialSlotImages
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeEdgeRefinement
open CutMeshEqualityPantsNativeFineFan CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeRefinementBoundary CutMeshEqualityPantsNativeRefinedIncidence
open CutMeshEqualityPantsRefinedFanSlots CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- Only matched original slots could identify a refined edge's open
point with a refined vertex. Both occurrences then carry their actual
subdivision labels. -/
theorem refined_edge_vertex_contact_only_on_slots (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {S U : NativeTriangle}
    (hS : S ∈ (fanTriangle P q).descendants n) (hU : U ∈ (fanTriangle P r).descendants n)
    {a b : ℍ} (he : s(a, b) ∈ triangleEdges S)
    {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openSpoke a b) (hv : v.val ∈ vertexSet U)
    (h : closedFaceMap P q u = closedFaceMap P r v) :
    ∃ i j, u.val ∈ openFaceSlot P q i ∧ v.val ∈ openFaceSlot P r j ∧
      openSlotImage P q i = openSlotImage P r j ∧
      s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)) ∧
      ∃ d : ℍ, s(v.val, d) ∈ edgePairs n (faceCorner P r j) (faceCorner P r (j + 1)) := by
  have hdq := CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2
  have hdr := CutMeshFanCoverage.fanTriangle_determinant_ne P r.1 r.2
  by_cases hi : u.val ∈ interior (faceDomain P q) ∨ v.val ∈ interior (faceDomain P r)
  · obtain ⟨hqr, huv⟩ := cut_contact_of_either_parent_interior P hi h
    subst r
    exact (descendant_vertex_not_mem_open_edge n hdq hU hS hv he (huv ▸ hu)).elim
  · obtain ⟨i, hui⟩ := open_edge_boundary_mem_open_slot P q n hS he hu (fun hh => hi (Or.inl hh))
    obtain ⟨j, hvj, hj⟩ := boundary_lift_on_matching_open_slot P hui (fun hh => hi (Or.inr hh)) h
    exact ⟨i, j, hui, hvj, hj,
      descendant_edge_on_side_of_open_contact n hdq hS (fan_slot_edge P q i) he hu
        ((openFaceSlot_eq_sdiff P q i).le hui).1,
      descendant_vertex_is_slot_endpoint n hdr hU (fan_slot_edge P r j) hv
        ((openFaceSlot_eq_sdiff P r j).le hvj).1⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedVertexFibre
