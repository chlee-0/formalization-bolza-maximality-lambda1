/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistTriangleGerm
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedCWStrata
import Bolza.ThinPartJunctionCorners
import Bolza.ThinPartTriangleAngles
import Bolza.ThinPartTriangleDirections

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeGerm

open Set Filter Topology
open CutMeshExistSlotHalves CutMeshExistSlotHeight CutMeshExistTriangleGerm
open CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeChildRotation CutMeshEqualityPantsNativeHeight
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open ThinPartFanMeasure ThinPartFanTriangles ThinPartJunctionCorners
open ThinPartNativeHalfspaces ThinPartTriangleAngles ThinPartTriangleDirections ThinPartTriangleSquare
open scoped UpperHalfPlane

private theorem swap_first (a b c : ℍ) (h : determinant a b c ≠ 0) :
    triangle b a c = triangle a b c ∧ determinant b a c ≠ 0 := by
  constructor
  · calc
      triangle b a c = triangle a c b := triangle_cyclic b a c
      _ = triangle a b c := triangle_swap a c b
  · rw [← determinant_cyclic b a c, determinant_swap]
    exact neg_ne_zero.mpr h

private theorem orient_first_edge (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {a b : ℍ} (he : s(a, b) = s(T.x, T.y)) :
    ∃ z : ℍ, T.region = triangle a b z ∧ determinant a b z ≠ 0 := by
  rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨T.z, rfl, h⟩
  · obtain ⟨hr, hd⟩ := swap_first T.x T.y T.z h
    exact ⟨T.z, hr.symm, hd⟩

theorem orient_triangle_edge (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {a b : ℍ} (he : s(a, b) ∈ triangleEdges T) :
    ∃ z : ℍ, T.region = triangle a b z ∧ determinant a b z ≠ 0 := by
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at he
  rcases he with he | he | he
  · exact orient_first_edge T h he
  · obtain ⟨z, hr, hd⟩ := orient_first_edge (rotate T) (by rwa [rotate_det]) he
    rw [rotate_region] at hr
    exact ⟨z, hr, hd⟩
  · obtain ⟨z, hr, hd⟩ := orient_first_edge (rotate (rotate T)) (by rwa [rotate_det, rotate_det]) he
    rw [rotate_region, rotate_region] at hr
    exact ⟨z, hr, hd⟩

/-- In the same ordered spoke coordinates, every incident triangle
occupies a closed half-neighborhood at an open point of that spoke. -/
theorem native_edge_germ (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {a b w : ℍ} (he : s(a, b) ∈ triangleEdges T) (hw : w ∈ openSpoke a b) :
    ∃ side : Bool, ∀ᶠ u in 𝓝 w,
      (u ∈ T.region ↔ u ∈ closedHalf (edgeHeight a b ∘ coordinates) side) ∧
      (u ∈ interior T.region ↔ u ∈ strictHalf (edgeHeight a b ∘ coordinates) side) := by
  obtain ⟨z, hr, hd⟩ := orient_triangle_edge T h he
  rw [hr]
  exact ⟨triangleSide a b z, triangle_germ_at_openSpoke hd hw⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeGerm
