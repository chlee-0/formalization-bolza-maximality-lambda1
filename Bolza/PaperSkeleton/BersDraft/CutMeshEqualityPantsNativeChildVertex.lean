/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildRotation
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildVertex

open Set
open ThinPartTriangleSquare
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeChildRotation
open CutMeshEqualityPantsNativeRefinement
open HyperellipticMidpoint
open scoped UpperHalfPlane

private theorem child_first_vertex (T : NativeTriangle)
    (h : determinant T.x T.y T.z ≠ 0) (i : Fin 4)
    (hi : T.x ∈ (T.child i).region) : T.x ∈ vertexSet (T.child i) := by
  let H := height T 0 1 1
  obtain ⟨hx, hy, hz⟩ := height_vertices T h 0 1 1
  change H.value T.x = 0 at hx
  change H.value T.y = 1 at hy
  change H.value T.z = 1 at hz
  have hy' : 0 < H.value T.y := by rw [hy]; exact zero_lt_one
  have hz' : 0 < H.value T.z := by rw [hz]; exact zero_lt_one
  obtain ⟨a, ha, _, ha'⟩ := height_midpoint H T.x T.y
  obtain ⟨b, _, _, hb'⟩ := height_midpoint H T.y T.z
  obtain ⟨c, hc, _, hc'⟩ := height_midpoint H T.x T.z
  rw [hx, hy] at ha'
  rw [hy, hz] at hb'
  rw [hx, hz] at hc'
  have hA : 0 < H.value (midpoint T.x T.y) := by linarith only [ha, ha']
  have hB : 0 < H.value (midpoint T.y T.z) := by linarith only [hb']
  have hC : 0 < H.value (midpoint T.x T.z) := by linarith only [hc, hc']
  rcases child_index_cases i with rfl | rfl | rfl | rfl
  · exact mem_insert _ _
  · have he := triangle_zero_empty (T.child 1) H hy' hB hA
    have hw : T.x ∈ (T.child 1).region ∩ H.zeroSet := ⟨hi, hx⟩
    exact ((he ▸ hw) : T.x ∈ (∅ : Set ℍ)).elim
  · have he := triangle_zero_empty (T.child 2) H hz' hC hB
    have hw : T.x ∈ (T.child 2).region ∩ H.zeroSet := ⟨hi, hx⟩
    exact ((he ▸ hw) : T.x ∈ (∅ : Set ℍ)).elim
  · have he := triangle_zero_empty (T.child 3) H hA hB hC
    have hw : T.x ∈ (T.child 3).region ∩ H.zeroSet := ⟨hi, hx⟩
    exact ((he ▸ hw) : T.x ∈ (∅ : Set ℍ)).elim

private theorem transfer_vertex (T : NativeTriangle) {w : ℍ}
    (h : ∀ i, w ∈ ((rotate T).child i).region → w ∈ vertexSet ((rotate T).child i)) :
    ∀ i, w ∈ (T.child i).region → w ∈ vertexSet (T.child i) := by
  intro i
  rcases child_index_cases i with rfl | rfl | rfl | rfl
  · simpa only [rotate_child_two] using h 2
  · simpa only [rotate_child_zero] using h 0
  · simpa only [rotate_child_one] using h 1
  · simpa only [rotate_child_three, rotate_region, rotate_vertices] using h 3

/-- An old corner that is in a child is one of that child's corners. -/
theorem child_parent_vertex (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {w : ℍ} (hw : w ∈ vertexSet T) (i : Fin 4) (hi : w ∈ (T.child i).region) :
    w ∈ vertexSet (T.child i) := by
  simp only [vertexSet, mem_insert_iff, mem_singleton_iff] at hw
  rcases hw with rfl | rfl | rfl
  · exact child_first_vertex T h i hi
  · exact transfer_vertex T (child_first_vertex (rotate T) (by rwa [rotate_det])) i hi
  · exact transfer_vertex T (transfer_vertex (rotate T)
      (child_first_vertex (rotate (rotate T)) (by rwa [rotate_det, rotate_det]))) i hi

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildVertex
