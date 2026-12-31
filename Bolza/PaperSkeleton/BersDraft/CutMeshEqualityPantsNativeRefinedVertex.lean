/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildVertex
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildSide
import Bolza.ThinPartTriangleDirections

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedVertex

open Set
open ThinPartFanMeasure ThinPartTriangleSquare
open CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeChildRotation
open CutMeshEqualityPantsNativeChildSide CutMeshEqualityPantsNativeChildVertex
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open scoped UpperHalfPlane

private theorem vertex_not_mem_first_open_edge (T : NativeTriangle)
    (h : determinant T.x T.y T.z ≠ 0) (hne : T.x ≠ T.y)
    {w : ℍ} (hw : w ∈ vertexSet T) : w ∉ openSpoke T.x T.y := by
  let H := height T 0 0 1
  obtain ⟨hx, hy, hz⟩ := height_vertices T h 0 0 1
  have hside := triangle_zero_side T H hx hy (show 0 < H.value T.z by
    change 0 < (height T 0 0 1).value T.z
    rw [hz]
    exact zero_lt_one)
  intro hOpen
  have hw' := (openSpoke_eq_sdiff hne).le hOpen
  simp only [vertexSet, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact hw'.2 (mem_insert _ _)
  · exact hw'.2 (mem_insert_of_mem _ (mem_singleton _))
  · exact one_ne_zero (hz.symm.trans (hside.symm.le hw'.1).2)

theorem vertex_not_mem_open_edge (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {w a b : ℍ} (hw : w ∈ vertexSet T) (he : s(a, b) ∈ triangleEdges T) :
    w ∉ openSpoke a b := by
  obtain ⟨hxy, hxz, hyz⟩ := ThinPartTriangleDirections.determinant_vertices T.x T.y T.z h
  have hx := vertex_not_mem_first_open_edge T h hxy hw
  have hy := vertex_not_mem_first_open_edge (rotate T) (by rwa [rotate_det]) hyz
    (by rwa [rotate_vertices])
  have hz := vertex_not_mem_first_open_edge (rotate (rotate T))
    (by rwa [rotate_det, rotate_det]) hxz.symm (by rwa [rotate_vertices, rotate_vertices])
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at he
  rcases he with he | he | he <;> rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hx
  · unfold openSpoke at hx ⊢
    rwa [openSegment_symm]
  · exact hy
  · change w ∉ openSpoke T.z T.y
    change w ∉ openSpoke T.y T.z at hy
    unfold openSpoke at hy ⊢
    rwa [openSegment_symm]
  · exact hz
  · change w ∉ openSpoke T.x T.z
    change w ∉ openSpoke T.z T.x at hz
    unfold openSpoke at hz ⊢
    rwa [openSegment_symm]

/-- An original corner can appear in a descendant only as a corner. -/
theorem descendant_parent_vertex (n : ℕ) {T S : NativeTriangle}
    (h : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n)
    {w : ℍ} (hw : w ∈ vertexSet T) (hmem : w ∈ S.region) : w ∈ vertexSet S := by
  induction n generalizing T with
  | zero =>
    have he : S = T := mem_singleton_iff.mp hS
    subst T
    exact hw
  | succ n ih =>
    obtain ⟨i, hi⟩ := mem_iUnion.mp hS
    exact ih (child_det T h i) hi
      (child_parent_vertex T h hw i (NativeTriangle.descendant_region_subset hi hmem))

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedVertex
