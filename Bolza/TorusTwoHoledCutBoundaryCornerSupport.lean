/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCoarseInteriorContact
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHeight
import Bolza.ThinPartFanMeasure
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildSide
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeRefinement
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideConverse
import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutBoundaryCornerSupport

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.BersDraft
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeRefinedIncidence CutMeshEqualityPantsNativeChildSide
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeEdgeRefinement
open CutMeshEqualityPantsNativeSideConverse (edge_end_ne)
open CutMeshEqualityPantsNativeHeight CutMeshTriangleBoundary
open ThinPartTriangleSquare ThinPartFanTriangles
open ThinPartFanMeasure (spoke)
open TorusTwoHoledCutMarkedClipping TorusTwoHoledCutClippedTriangles TorusTwoHoledCutClippedRefinement
open scoped UpperHalfPlane

variable {X : Surface} {n d : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}
variable {P : MarkedClipping c o}

/-- A refined vertex on its coarse boundary is either a coarse vertex
or an endpoint of the actual midpoint subdivision of an open coarse side. -/
theorem boundary_corner_support (p : RefinedFace P d) {u : ℍ}
    (hu : u ∈ vertexSet p.2.val) (hbd : u ∉ interior (nativeTriangle P p.1).region) :
    u ∈ vertexSet (nativeTriangle P p.1) ∨
      ∃ l r z : ℍ, s(l, r) ∈ triangleEdges (nativeTriangle P p.1) ∧
        u ∈ openSpoke l r ∧ s(u, z) ∈ edgePairs d l r := by
  let T := nativeTriangle P p.1
  have hd : determinant T.x T.y T.z ≠ 0 := triangle_nondegenerate P p.1
  have huR := NativeTriangle.descendant_region_subset p.2.property (vertexSet_subset_region _ hu)
  by_cases hroot : u ∈ vertexSet T
  · exact Or.inl hroot
  right
  have hs {l r : ℍ} (he : s(l, r) ∈ triangleEdges T) (h : u ∈ spoke l r) :
      ∃ z : ℍ, u ∈ openSpoke l r ∧ s(u, z) ∈ edgePairs d l r := by
    have hEnds := edge_vertices he
    have hne : u ∉ ({l, r} : Set ℍ) := by
      intro hm
      rcases mem_insert_iff.mp hm with hl | hr
      · apply hroot
        rw [hl]
        exact hEnds.1
      · apply hroot
        rw [mem_singleton_iff.mp hr]
        exact hEnds.2
    obtain ⟨z, hz⟩ := descendant_vertex_is_slot_endpoint d hd p.2.property he hu h
    exact ⟨z, (openSpoke_eq_sdiff (edge_end_ne T hd he)).symm.le ⟨h, hne⟩, hz⟩
  have hb : u ∈ triangle T.x T.y T.z \ interior (triangle T.x T.y T.z) := ⟨huR, hbd⟩
  rw [triangle_sdiff_interior_eq_spokes T.x T.y T.z hd] at hb
  rcases hb with h | h | h
  · have he : s(T.x, T.y) ∈ triangleEdges T := mem_insert _ _
    obtain ⟨z, hz⟩ := hs he h
    exact ⟨T.x, T.y, z, he, hz⟩
  · have he : s(T.y, T.z) ∈ triangleEdges T := mem_insert_of_mem _ (mem_insert _ _)
    obtain ⟨z, hz⟩ := hs he h
    exact ⟨T.y, T.z, z, he, hz⟩
  · have he : s(T.x, T.z) ∈ triangleEdges T := by
      rw [Sym2.eq_swap (a := T.x) (b := T.z)]
      exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))
    obtain ⟨z, hz⟩ := hs he h
    exact ⟨T.x, T.z, z, he, hz⟩

/-- An open slot touching the coarse boundary lies along a coarse side. -/
def OpenLeafBoundarySide (P : MarkedClipping c o) (d : ℕ) : Prop :=
  ∀ (q : RefinedFace P d) {a b u : ℍ}, s(a, b) ∈ triangleEdges q.2.val →
    u ∈ openSpoke a b → u ∉ interior (nativeTriangle P q.1).region →
    ∃ p r : ℍ, s(p, r) ∈ triangleEdges (nativeTriangle P q.1) ∧
      u ∈ openSpoke p r ∧ s(a, b) ∈ edgePairs d p r

/-- A coarse vertex and a point on an open coarse side have distinct projections. -/
def CoarseVertexAvoidsOpenSide (P : MarkedClipping c o) : Prop :=
  ∀ (q r : Face P) {u v a b : ℍ}, u ∈ vertexSet (nativeTriangle P q) →
    s(a, b) ∈ triangleEdges (nativeTriangle P r) → v ∈ openSpoke a b →
    X.projection u ≠ X.projection v

end Bolza.TorusTwoHoledCutBoundaryCornerSupport
