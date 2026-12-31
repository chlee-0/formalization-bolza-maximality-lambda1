/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistParentInteriorVertex
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWStrata

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedVertexStrata

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels CutMeshExistParentInteriorVertex
open CutMeshExistRefinedGraphCover
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeSideConverse
open CutMeshEqualityPantsRefinedCWStrata CutMeshEqualityPantsRefinedCutIncidence
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n : ℕ}

private theorem mem_vertexSet_of_spoke_of_not_open {T : NativeTriangle} {a b u : ℍ}
    (hd : ThinPartTriangleSquare.determinant T.x T.y T.z ≠ 0) (he : s(a, b) ∈ triangleEdges T)
    (hu : u ∈ spoke a b) (hn : u ∉ openSpoke a b) : u ∈ vertexSet T := by
  by_contra h
  obtain ⟨ha, hb⟩ := CutMeshEqualityPantsNativeChildSide.edge_vertices he
  exact hn ((openSpoke_eq_sdiff (edge_end_ne T hd he)).symm.le ⟨hu, fun hab => h (pair_subset ha hb hab)⟩)

private theorem exists_corner_at_vertexSet (T : NativeTriangle) {u : ℍ} (hu : u ∈ vertexSet T) :
    ∃ i : Fin 3, nativeCorner T i = u := by
  simp only [vertexSet, mem_insert_iff, mem_singleton_iff] at hu
  rcases hu with h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩

/-- Any closed descendant through a cut vertex meets it at one of its
corners, including when either representative lies on an original slot. -/
theorem cut_refined_corner_of_contact (s t : RefinedFace P k n) (i : Fin 3)
    (w : t.2.val.region) (h : (refinedFaceMap t w).val = refinedCornerImage s i) :
    ∃ j : Fin 3, nativeCorner t.2.val j = w.val ∧ refinedCornerImage t j = refinedCornerImage s i := by
  let p := cornerParentPoint s i
  let u := parentPoint t w
  have hp : p.val ∈ vertexSet s.2.val := (cornerParentPoint_val s i).symm ▸ nativeCorner_mem_vertexSet s.2.val i
  have he : closedFaceMap P t.1.val u = closedFaceMap P s.1.val p := h
  have hi : w.val ∉ interior t.2.val.region := fun hw =>
    cut_vertex_not_mem_open_refined_face P n t.2.property s.2.property p hp ⟨u, hw, he⟩
  have hs (a b : ℍ) (hab : s(a, b) ∈ triangleEdges t.2.val) (hsp : w.val ∈ spoke a b) :
      w.val ∈ vertexSet t.2.val :=
    mem_vertexSet_of_spoke_of_not_open (refinedFace_det_ne t) hab hsp (fun hw =>
      cut_vertex_not_mem_refined_open_edge P n t.2.property s.2.property hab p hp ⟨u, hw, he⟩)
  let T := t.2.val
  have hrim : w.val ∈ spoke T.x T.y ∪ (spoke T.y T.z ∪ spoke T.x T.z) :=
    (triangle_sdiff_interior_eq_spokes T.x T.y T.z (refinedFace_det_ne t)).le ⟨w.property, hi⟩
  have hv : w.val ∈ vertexSet T := by
    rcases hrim with hxy | hyz | hxz
    · exact hs T.x T.y (mem_insert _ _) hxy
    · exact hs T.y T.z (mem_insert_of_mem _ (mem_insert _ _)) hyz
    · exact hs T.x T.z (mem_insert_of_mem _ (mem_insert_of_mem _
        (mem_singleton_iff.mpr Sym2.eq_swap))) hxz
  obtain ⟨j, hj⟩ := exists_corner_at_vertexSet T hv
  exact ⟨j, hj, (refinedCornerImage_eq t j u hj).trans h⟩

/-- Closed graph incidence at a cut vertex is incidence of a developed
corner occurrence. The deck motion is retained. -/
theorem developed_corner_of_graph (s : RefinedFace P k n) (i : Fin 3)
    {t : RefinedFace P k n} {g : X.group} {z : ℍ}
    (h : (z, refinedCornerImage s i) ∈ refinedGraph t g) :
    ∃ j : Fin 3, (g : ℍ ≃ᵢ ℍ) (nativeCorner t.2.val j) = z ∧
      refinedCornerImage t j = refinedCornerImage s i := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨j, hj, hj'⟩ := cut_refined_corner_of_contact s t i w (congrArg Prod.snd hw)
  exact ⟨j, (congrArg (g : ℍ ≃ᵢ ℍ) hj).trans (congrArg Prod.fst hw), hj'⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistDevelopedVertexStrata
