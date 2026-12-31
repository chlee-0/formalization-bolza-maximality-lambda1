/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeFineFan
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedIncidence
public import Bolza.PaperSkeleton.BersDraft.CutMeshGlobalFaceIncidence
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistEndpoints
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedFanSlots

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshPolygonMarks CutMeshExistCorners
open CutMeshExistEndpoints CutMeshRadialSlotImages CutMeshFaceFibres CutMeshGlobalFaceIncidence
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeEdgeSupport
open CutMeshEqualityPantsNativeRefinedVertex CutMeshEqualityPantsNativeChildSide
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeFineFan
open CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartTriangleSquare
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem fan_slot_edge (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    s(faceCorner P q i, faceCorner P q (i + 1)) ∈ triangleEdges (fanTriangle P q) := by
  fin_cases i
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_insert _ _)
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

private theorem fan_corner_vertex (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    faceCorner P q i ∈ vertexSet (fanTriangle P q) := by
  fin_cases i
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_insert _ _)
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

/-- A boundary point in the interior of a descendant edge lies in
an original open slot. -/
theorem open_edge_boundary_mem_open_slot (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (n : ℕ) {S : NativeTriangle} (hS : S ∈ (fanTriangle P q).descendants n)
    {a b w : ℍ} (he : s(a, b) ∈ triangleEdges S) (hw : w ∈ CutMeshTriangleBoundary.openSpoke a b)
    (hn : w ∉ interior (faceDomain P q)) : ∃ i, w ∈ openFaceSlot P q i := by
  have hd : determinant (fanTriangle P q).x (fanTriangle P q).y (fanTriangle P q).z ≠ 0 :=
    CutMeshFanCoverage.fanTriangle_determinant_ne P q.1 q.2
  have hreg : w ∈ S.region := edge_spoke_subset_region he (openSpoke_subset_spoke a b hw)
  have hb : w ∈ faceDomain P q \ interior (faceDomain P q) :=
    ⟨NativeTriangle.descendant_region_subset hS hreg, hn⟩
  rw [faceBoundary_eq_vertices_union_openSlots P q] at hb
  rcases hb with ⟨i, hi⟩ | hs
  · have hv : w ∈ vertexSet (fanTriangle P q) := hi ▸ fan_corner_vertex P q i
    exact (vertex_not_mem_open_edge S (NativeTriangle.descendant_det_ne hd hS)
      (descendant_parent_vertex n hd hS hv hreg) he hw).elim
  · exact mem_iUnion.mp hs

/-- A cut fibre that touches a parent interior has one native lift in
one parent. -/
theorem cut_contact_of_either_parent_interior (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hi : u.val ∈ interior (faceDomain P q) ∨ v.val ∈ interior (faceDomain P r))
    (he : closedFaceMap P q u = closedFaceMap P r v) : q = r ∧ u.val = v.val := by
  rcases hi with hu | hv
  · exact ⟨face_eq_of_interior_contact P hu he, faceLift_eq_of_interior_contact P hu he⟩
  · exact ⟨(face_eq_of_interior_contact P hv he.symm).symm,
      (faceLift_eq_of_interior_contact P hv he.symm).symm⟩

/-- A boundary representative of an open-slot point lies on a matched
open slot, even when the two representatives come from the same face. -/
theorem boundary_lift_on_matching_open_slot (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {i : Fin 3} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openFaceSlot P q i) (hv : v.val ∉ interior (faceDomain P r))
    (he : closedFaceMap P q u = closedFaceMap P r v) :
    ∃ j, v.val ∈ openFaceSlot P r j ∧ openSlotImage P q i = openSlotImage P r j := by
  have hbound : v.val ∈ faceDomain P r \ interior (faceDomain P r) := ⟨v.property, hv⟩
  rw [faceBoundary_eq_vertices_union_openSlots P r] at hbound
  rcases hbound with ⟨j, hj⟩ | hs
  · have hc : cornerImage P r j = closedFaceMap P r v :=
      congrArg (closedFaceMap P r) (Subtype.ext hj)
    exact (cornerImage_not_mem_openSlot P q r i j ⟨u, hu, he.trans hc.symm⟩).elim
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hs
    exact ⟨j, hj, openSlotImage_eq_of_contact P
      ⟨closedFaceMap P q u, ⟨u, hu, rfl⟩, ⟨v, hj, he.symm⟩⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedFanSlots
