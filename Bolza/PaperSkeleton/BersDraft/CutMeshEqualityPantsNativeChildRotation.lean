/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHeight
import Bolza.ThinPartJunctionCorners
import Bolza.ThinPartTriangleDirections
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildRotation

open Set
open HyperellipticMidpoint
open ThinPartJunctionCorners ThinPartTriangleDirections ThinPartTriangleSquare
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeHeight

theorem child_index_cases (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  fin_cases i <;> decide +kernel

def rotate (T : NativeTriangle) : NativeTriangle := ⟨T.y, T.z, T.x⟩

theorem rotate_region (T : NativeTriangle) : (rotate T).region = T.region :=
  (triangle_cyclic T.x T.y T.z).symm

theorem rotate_vertices (T : NativeTriangle) : vertexSet (rotate T) = vertexSet T := by
  ext w
  simp only [vertexSet, rotate, mem_insert_iff, mem_singleton_iff]
  tauto

theorem rotate_edges (T : NativeTriangle) : triangleEdges (rotate T) = triangleEdges T := by
  ext e
  simp only [triangleEdges, rotate, mem_insert_iff, mem_singleton_iff]
  tauto

theorem rotate_det (T : NativeTriangle) :
    determinant (rotate T).x (rotate T).y (rotate T).z = determinant T.x T.y T.z :=
  determinant_cyclic T.x T.y T.z

theorem rotate_child_zero (T : NativeTriangle) : (rotate T).child 0 = T.child 1 := by
  change NativeTriangle.mk T.y (midpoint T.y T.z) (midpoint T.y T.x) = _
  rw [midpoint_comm T.y T.x] <;> rfl

theorem rotate_child_one (T : NativeTriangle) : (rotate T).child 1 = T.child 2 := by
  change NativeTriangle.mk T.z (midpoint T.z T.x) (midpoint T.y T.z) = _
  rw [midpoint_comm T.z T.x] <;> rfl

theorem rotate_child_two (T : NativeTriangle) : (rotate T).child 2 = T.child 0 := by
  change NativeTriangle.mk T.x (midpoint T.y T.x) (midpoint T.z T.x) = _
  rw [midpoint_comm T.y T.x, midpoint_comm T.z T.x] <;> rfl

theorem rotate_child_three (T : NativeTriangle) : (rotate T).child 3 = rotate (T.child 3) := by
  change NativeTriangle.mk (midpoint T.y T.z) (midpoint T.z T.x) (midpoint T.y T.x) = _
  rw [midpoint_comm T.z T.x, midpoint_comm T.y T.x] <;> rfl

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildRotation
