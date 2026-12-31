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

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedEdgeFibre

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshPolygonMarks CutMeshRadialSlotImages
open CutMeshEqualityPantsNativeEdgeRefinement CutMeshEqualityPantsNativeFineFan
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeRefinedIncidence CutMeshEqualityPantsRefinedFanSlots
open CutMeshTriangleBoundary CutTopologyCuffAxes CutTopologyCuffCylinder
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- Contact between two refined open edges either identifies them
upstairs or occurs in the prescribed refinements of matched slots. -/
theorem refined_edge_contact_in_parent_or_slots (P : MarkedPolygonFamily A D x) (n : ℕ)
    {q r : FanFace P} {S U : NativeTriangle}
    (hS : S ∈ (fanTriangle P q).descendants n) (hU : U ∈ (fanTriangle P r).descendants n)
    {a b d e : ℍ} (ha : s(a, b) ∈ triangleEdges S) (hb : s(d, e) ∈ triangleEdges U)
    {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openSpoke a b) (hv : v.val ∈ openSpoke d e)
    (h : closedFaceMap P q u = closedFaceMap P r v) :
    (q = r ∧ s(a, b) = s(d, e)) ∨
      ∃ i j, u.val ∈ openFaceSlot P q i ∧ v.val ∈ openFaceSlot P r j ∧
        openSlotImage P q i = openSlotImage P r j ∧
        s(a, b) ∈ edgePairs n (faceCorner P q i) (faceCorner P q (i + 1)) ∧
        s(d, e) ∈ edgePairs n (faceCorner P r j) (faceCorner P r (j + 1)) := by
  have hdq := CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2
  have hdr := CutMeshFanCoverage.fanTriangle_determinant_ne P r.1 r.2
  by_cases hi : u.val ∈ interior (faceDomain P q) ∨ v.val ∈ interior (faceDomain P r)
  · obtain ⟨hqr, huv⟩ := cut_contact_of_either_parent_interior P hi h
    subst r
    exact Or.inl ⟨rfl, descendant_edges_eq_of_open_contact n hdq hS hU ha hb hu (huv.symm ▸ hv)⟩
  · obtain ⟨i, hui⟩ := open_edge_boundary_mem_open_slot P q n hS ha hu (fun hh => hi (Or.inl hh))
    obtain ⟨j, hvj, hj⟩ := boundary_lift_on_matching_open_slot P hui (fun hh => hi (Or.inr hh)) h
    exact Or.inr ⟨i, j, hui, hvj, hj,
      descendant_edge_on_side_of_open_contact n hdq hS (fan_slot_edge P q i) ha hu
        ((openFaceSlot_eq_sdiff P q i).le hui).1,
      descendant_edge_on_side_of_open_contact n hdr hU (fan_slot_edge P r j) hb hv
        ((openFaceSlot_eq_sdiff P r j).le hvj).1⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedEdgeFibre
