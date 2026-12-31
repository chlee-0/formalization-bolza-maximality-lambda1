/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildRotation
public import Bolza.PaperSkeleton.BersDraft.CutMeshTriangleBoundary
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildSide

open Set
open ThinPartNativeHalfspaces ThinPartFanTriangles ThinPartFanMeasure ThinPartTriangleSquare
open CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeChildRotation
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open CutMeshEqualityPantsNativeMidpoint
open HyperellipticMidpoint
open scoped UpperHalfPlane

theorem child_mem (T : NativeTriangle) (i : Fin 4) : T.child i ∈ T.descendants 1 :=
  mem_iUnion.mpr ⟨i, mem_singleton _⟩

theorem child_subset (T : NativeTriangle) (i : Fin 4) : (T.child i).region ⊆ T.region :=
  NativeTriangle.descendant_region_subset (child_mem T i)

theorem child_det (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0) (i : Fin 4) :
    determinant (T.child i).x (T.child i).y (T.child i).z ≠ 0 :=
  NativeTriangle.descendant_det_ne h (child_mem T i)

theorem vertexSet_subset_region (T : NativeTriangle) : vertexSet T ⊆ T.region := by
  intro w hw
  rcases (show w = T.x ∨ w = T.y ∨ w = T.z from by
    simpa only [vertexSet, mem_insert_iff, mem_singleton_iff] using hw) with rfl | rfl | rfl
  · exact T.vertices_mem.1
  · exact T.vertices_mem.2.1
  · exact T.vertices_mem.2.2

theorem edge_vertices {T : NativeTriangle} {p q : ℍ} (h : s(p, q) ∈ triangleEdges T) :
    p ∈ vertexSet T ∧ q ∈ vertexSet T := by
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at h
  rcases h with h | h | h <;> rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [vertexSet]

inductive SideTrace (U : NativeTriangle) (p q : ℍ) : Prop
  | empty (trace : U.region ∩ spoke p q = ∅)
  | point (trace : U.region ∩ spoke p q = {midpoint p q})
      (vertex : midpoint p q ∈ vertexSet U)
  | left (trace : U.region ∩ spoke p q = spoke p (midpoint p q))
      (edge : s(p, midpoint p q) ∈ triangleEdges U)
  | right (trace : U.region ∩ spoke p q = spoke (midpoint p q) q)
      (edge : s(midpoint p q, q) ∈ triangleEdges U)

theorem SideTrace.symm {U : NativeTriangle} {p q : ℍ} (h : SideTrace U p q) : SideTrace U q p := by
  rcases h with h | ⟨h, hv⟩ | ⟨h, he⟩ | ⟨h, he⟩
  · exact .empty (by rw [spoke_symm q p, h])
  · exact .point (by rw [spoke_symm q p, midpoint_comm q p, h])
      (by rw [midpoint_comm q p]; exact hv)
  · exact .right (by rw [spoke_symm q p, midpoint_comm q p, spoke_symm _ p, h])
      (by rw [midpoint_comm q p, Sym2.eq_swap]; exact he)
  · exact .left (by rw [spoke_symm q p, midpoint_comm q p, spoke_symm q _, h])
      (by rw [midpoint_comm q p, Sym2.eq_swap]; exact he)

theorem sideTrace_rotate {T : NativeTriangle} {p q : ℍ} (h : SideTrace (rotate T) p q) :
    SideTrace T p q := by
  rcases h with h | ⟨h, hv⟩ | ⟨h, he⟩ | ⟨h, he⟩
  · exact .empty (by rwa [rotate_region] at h)
  · exact .point (by rwa [rotate_region] at h) (by rwa [rotate_vertices] at hv)
  · exact .left (by rwa [rotate_region] at h) (by rwa [rotate_edges] at he)
  · exact .right (by rwa [rotate_region] at h) (by rwa [rotate_edges] at he)

private theorem first_side_midpoints (T : NativeTriangle)
    (h : determinant T.x T.y T.z ≠ 0) :
    let H := height T 0 0 1
    H.value (midpoint T.x T.y) = 0 ∧
      0 < H.value (midpoint T.y T.z) ∧ 0 < H.value (midpoint T.x T.z) := by
  let H := height T 0 0 1
  obtain ⟨hx, hy, hz⟩ := height_vertices T h 0 0 1
  obtain ⟨s, _, _, hs⟩ := height_midpoint H T.x T.y
  obtain ⟨t, ht, _, hty⟩ := height_midpoint H T.y T.z
  obtain ⟨u, hu, _, huz⟩ := height_midpoint H T.x T.z
  change H.value T.x = 0 at hx
  change H.value T.y = 0 at hy
  change H.value T.z = 1 at hz
  rw [hx, hy] at hs
  rw [hy, hz] at hty
  rw [hx, hz] at huz
  exact ⟨by linarith only [hs], by linarith only [hty, ht], by linarith only [huz, hu]⟩

theorem child_first_side (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0) (i : Fin 4) :
    SideTrace (T.child i) T.x T.y := by
  let H := height T 0 0 1
  obtain ⟨hx, hy, hz⟩ := height_vertices T h 0 0 1
  obtain ⟨ha, hb, hc⟩ := first_side_midpoints T h
  have htz : spoke T.x T.y = T.region ∩ H.zeroSet :=
    (triangle_zero_side T H hx hy (by change 0 < (height T 0 0 1).value T.z; rw [hz]; exact zero_lt_one)).symm
  have trace (j : Fin 4) : (T.child j).region ∩ spoke T.x T.y =
      (T.child j).region ∩ H.zeroSet := by
    rw [htz, ← inter_assoc, inter_eq_left.mpr (child_subset T j)]
  rcases child_index_cases i with rfl | rfl | rfl | rfl
  · exact .left ((trace 0).trans (triangle_zero_side (T.child 0) H hx ha hc))
      (mem_insert _ _)
  · refine .right ((trace 1).trans ?_) (mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _)))
    have he := triangle_zero_side (rotate (rotate (T.child 1))) H ha hy hb
    rwa [rotate_region, rotate_region] at he
  · exact .empty ((trace 2).trans
      (triangle_zero_empty (T.child 2) H (by change 0 < (height T 0 0 1).value T.z; rw [hz]; exact zero_lt_one) hc hb))
  · exact .point ((trace 3).trans (triangle_zero_first (T.child 3) H ha hb hc)) (mem_insert _ _)

private theorem transfer_rotated_children (T : NativeTriangle) {p q : ℍ}
    (h : ∀ i, SideTrace ((rotate T).child i) p q) : ∀ i, SideTrace (T.child i) p q := by
  intro i
  rcases child_index_cases i with rfl | rfl | rfl | rfl
  · simpa only [rotate_child_two] using h 2
  · simpa only [rotate_child_zero] using h 0
  · simpa only [rotate_child_one] using h 1
  · exact sideTrace_rotate (by simpa only [rotate_child_three] using h 3)

/-- A child meets an original closed side in one half, the midpoint, or
the empty set. The nonempty traces carry actual child labels. -/
theorem child_side (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {p q : ℍ} (he : s(p, q) ∈ triangleEdges T) (i : Fin 4) : SideTrace (T.child i) p q := by
  have hxy := child_first_side T h
  have hyz := transfer_rotated_children T (child_first_side (rotate T) (by rwa [rotate_det]))
  have hzx' := transfer_rotated_children (rotate T)
    (child_first_side (rotate (rotate T)) (by rwa [rotate_det, rotate_det]))
  have hzx := transfer_rotated_children T hzx'
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at he
  rcases he with he | he | he <;> rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxy i
  · exact (hxy i).symm
  · exact hyz i
  · exact (hyz i).symm
  · exact hzx i
  · exact (hzx i).symm

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeChildSide
