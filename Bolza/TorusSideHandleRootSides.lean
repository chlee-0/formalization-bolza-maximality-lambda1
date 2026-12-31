/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleRootRadialContact
public import Bolza.TorusTwoHoledCutClippedRefinement
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedIncidence

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleRootSides

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open CutMeshFanBases CutMeshTriangleBoundary CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeRefinementBoundary CutMeshEqualityPantsNativeRefinedIncidence
open CutMeshEqualityPantsNativeChildSide CutMeshEqualityPantsNativeEdgeSupport
open CutMeshEqualityPantsNativeHeight (vertexSet)
open CutMeshEqualityPantsNativeRefinedVertex CutMeshEqualityPantsNativeSideConverse CutMeshEqualityPantsNativeEdgeRefinement
open CutTopologyPolygonBoundary
open ThinPartFanMeasure ThinPartFanTriangles ThinPartNativeHalfspaces ThinPartTriangleSquare
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open TorusSideHandleClippedBaseData
open scoped UpperHalfPlane

variable {X : Surface} {n d : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

theorem coarse_radial_end_frontier (P : MarkedClipping c o) (q : Face P) {p : ℍ}
    (hp : p = baseLeft q.2 ∨ p = baseRight q.2) :
    coordinates p ∈ frontier (weakRegion P.axes o (P.center q.1).val) := by
  apply clipped_base_mem_frontier P q
  rcases hp with rfl | rfl
  · exact (spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _)
  · exact (spoke_mem_iff _ _ _).mpr (right_mem_segment ℝ _ _)

theorem root_side_eq_base_or_radial (P : MarkedClipping c o) (q : Face P) {a b : ℍ}
    (he : s(a, b) ∈ triangleEdges (nativeTriangle P q)) :
    s(a, b) = s(baseLeft q.2, baseRight q.2) ∨
      ∃ p : ℍ, (p = baseLeft q.2 ∨ p = baseRight q.2) ∧
        s(a, b) = s((P.center q.1).val, p) := by
  change s(a, b) ∈
    ({s((P.center q.1).val, baseLeft q.2), s(baseLeft q.2, baseRight q.2),
      s(baseRight q.2, (P.center q.1).val)} : Set (Sym2 ℍ)) at he
  simp only [mem_insert_iff, mem_singleton_iff] at he
  rcases he with h | h | h
  · exact Or.inr ⟨baseLeft q.2, Or.inl rfl, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨baseRight q.2, Or.inr rfl, h.trans (Sym2.eq_swap (a := baseRight q.2) (b := (P.center q.1).val))⟩

/-- An open descendant edge point on the boundary of its root
belongs to the open part of a parent side, and the descendant edge
is one of the subdivisions of that side. -/
theorem leaf_open_boundary_side (P : MarkedClipping c o) (q : RefinedFace P d)
    {a b u : ℍ} (he : s(a, b) ∈ triangleEdges q.2.val)
    (hu : u ∈ openSpoke a b) (hbd : u ∉ interior (nativeTriangle P q.1).region) :
    ∃ p r : ℍ, s(p, r) ∈ triangleEdges (nativeTriangle P q.1) ∧
      u ∈ openSpoke p r ∧ s(a, b) ∈ edgePairs d p r := by
  let T := nativeTriangle P q.1
  have hT : determinant T.x T.y T.z ≠ 0 := triangle_nondegenerate P q.1
  have huS := edge_spoke_subset_region he (openSpoke_subset_spoke _ _ hu)
  have huT := NativeTriangle.descendant_region_subset q.2.property huS
  have hboundary : u ∈ triangle T.x T.y T.z \ interior (triangle T.x T.y T.z) := ⟨huT, hbd⟩
  rw [triangle_sdiff_interior_eq_spokes T.x T.y T.z hT] at hboundary
  have H {l r : ℍ} (hs : s(l, r) ∈ triangleEdges T) (hside : u ∈ spoke l r) :
      u ∈ openSpoke l r ∧ s(a, b) ∈ edgePairs d l r := by
    have hn : u ∉ ({l, r} : Set ℍ) := by
      intro h
      obtain ⟨hl, hr⟩ := edge_vertices hs
      have hv : u ∈ vertexSet T := by
        rcases mem_insert_iff.mp h with h | h
        · exact h.symm ▸ hl
        · exact (mem_singleton_iff.mp h).symm ▸ hr
      exact vertex_not_mem_open_edge q.2.val (NativeTriangle.descendant_det_ne hT q.2.property)
        (descendant_parent_vertex d hT q.2.property hv huS) he hu
    exact ⟨(openSpoke_eq_sdiff (edge_end_ne T hT hs)).symm.le ⟨hside, hn⟩,
      descendant_edge_on_side_of_open_contact d hT q.2.property hs he hu hside⟩
  rcases hboundary with h | h | h
  · have hs : s(T.x, T.y) ∈ triangleEdges T := mem_insert _ _
    exact ⟨T.x, T.y, hs, H hs h⟩
  · have hs : s(T.y, T.z) ∈ triangleEdges T := mem_insert_of_mem _ (mem_insert _ _)
    exact ⟨T.y, T.z, hs, H hs h⟩
  · have hs : s(T.x, T.z) ∈ triangleEdges T := by
      rw [Sym2.eq_swap (a := T.x) (b := T.z)]
      exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
    exact ⟨T.x, T.z, hs, H hs h⟩

end Bolza.TorusSideHandleRootSides
