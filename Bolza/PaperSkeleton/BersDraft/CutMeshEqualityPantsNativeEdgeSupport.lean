/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideConverse
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport

open Set
open ThinPartFanMeasure ThinPartFanTriangles ThinPartNativeHalfspaces ThinPartTriangleSquare
open CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeChildRotation
open CutMeshEqualityPantsNativeChildSide CutMeshEqualityPantsNativeSideConverse
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open scoped UpperHalfPlane

theorem openSpoke_subset_spoke (a b : ℍ) : openSpoke a b ⊆ spoke a b := by
  intro w hw
  exact (spoke_mem_iff a b w).mpr (openSegment_subset_segment ℝ _ _ hw)

theorem edge_spoke_subset_region {T : NativeTriangle} {a b : ℍ}
    (he : s(a, b) ∈ triangleEdges T) : spoke a b ⊆ T.region := by
  have hxy : spoke T.x T.y ⊆ T.region := leftSpoke_subset_triangle T.x T.y T.z
  have hyz : spoke T.y T.z ⊆ T.region := baseSpoke_subset_triangle T.x T.y T.z
  have hzx : spoke T.z T.x ⊆ T.region := by
    rw [spoke_symm T.z T.x]
    exact rightSpoke_subset_triangle T.x T.y T.z
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at he
  rcases he with he | he | he <;> rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hxy
  · rwa [spoke_symm]
  · exact hyz
  · rwa [spoke_symm]
  · exact hzx
  · rwa [spoke_symm]

private theorem first_side_support (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0) :
    ∃ H : Height, (∀ w ∈ T.region, 0 ≤ H.value w) ∧
      T.region ∩ H.zeroSet = spoke T.x T.y := by
  let H := height T 0 0 1
  obtain ⟨hx, hy, hz⟩ := height_vertices T h 0 0 1
  have hz' : 0 < H.value T.z := by
    change 0 < (height T 0 0 1).value T.z
    rw [hz]
    exact zero_lt_one
  exact ⟨H, triangle_height_nonneg T H hx.ge hy.ge hz'.le, triangle_zero_side T H hx hy hz'⟩

/-- The closed side is the zero set of a nonnegative affine function
on the parent triangle. -/
theorem side_support (T : NativeTriangle) (h : determinant T.x T.y T.z ≠ 0)
    {p q : ℍ} (he : s(p, q) ∈ triangleEdges T) :
    ∃ H : Height, (∀ w ∈ T.region, 0 ≤ H.value w) ∧
      T.region ∩ H.zeroSet = spoke p q := by
  have hx := first_side_support T h
  have hy := first_side_support (rotate T) (by rwa [rotate_det])
  have hz := first_side_support (rotate (rotate T)) (by rwa [rotate_det, rotate_det])
  rw [rotate_region] at hy
  rw [rotate_region, rotate_region] at hz
  simp only [triangleEdges, mem_insert_iff, mem_singleton_iff] at he
  rcases he with he | he | he <;> rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hx
  · rw [spoke_symm T.y T.x]
    exact hx
  · exact hy
  · rw [spoke_symm T.z T.y]
    exact hy
  · exact hz
  · rw [spoke_symm T.x T.z]
    exact hz

/-- Contact at an open point of a segment forces both endpoints onto
the same supporting side of the parent. -/
theorem endpoints_on_side_of_open_contact (T : NativeTriangle)
    (h : determinant T.x T.y T.z ≠ 0) {p q a b w : ℍ}
    (he : s(p, q) ∈ triangleEdges T) (ha : a ∈ T.region) (hb : b ∈ T.region)
    (hw : w ∈ openSpoke a b) (hs : w ∈ spoke p q) :
    a ∈ spoke p q ∧ b ∈ spoke p q := by
  obtain ⟨H, hH, hside⟩ := side_support T h he
  have hzero : H.value w = 0 := (hside.symm.le hs).2
  change coordinates w ∈ openSegment ℝ (coordinates a) (coordinates b) at hw
  rw [openSegment_eq_image] at hw
  obtain ⟨t, ht, heq⟩ := hw
  change (1 - t) • coordinates a + t • coordinates b = coordinates w at heq
  rw [height_spoke (H := H) heq.symm] at hzero
  have ht₀ : 0 < 1 - t := sub_pos.mpr ht.2
  have ht₁ : 0 < t := ht.1
  have ha₀ := mul_nonneg ht₀.le (hH a ha)
  have hb₀ := mul_nonneg ht₁.le (hH b hb)
  have ha' : H.value a = 0 := (mul_eq_zero.mp (show (1 - t) * H.value a = 0 by
    linarith only [hzero, ha₀, hb₀])).resolve_left ht₀.ne'
  have hb' : H.value b = 0 := (mul_eq_zero.mp (show t * H.value b = 0 by
    linarith only [hzero, ha₀, hb₀])).resolve_left ht₁.ne'
  exact ⟨hside.le ⟨ha, ha'⟩, hside.le ⟨hb, hb'⟩⟩

theorem edge_eq_of_open_contact_with_side (T : NativeTriangle)
    (h : determinant T.x T.y T.z ≠ 0) {p q a b w : ℍ}
    (he : s(p, q) ∈ triangleEdges T) (hab : s(a, b) ∈ triangleEdges T)
    (hw : w ∈ openSpoke a b) (hs : w ∈ spoke p q) : s(a, b) = s(p, q) := by
  obtain ⟨ha, hb⟩ := edge_vertices hab
  obtain ⟨ha', hb'⟩ := endpoints_on_side_of_open_contact T h he
    (vertexSet_subset_region T ha) (vertexSet_subset_region T hb) hw hs
  exact mem_singleton_iff.mp (descendant_edge_on_parent_side 0 T T h (mem_singleton T)
    he hab ha' hb')

theorem openSpoke_eq_of_pair_eq {a b p q : ℍ} (h : s(a, b) = s(p, q)) :
    openSpoke a b = openSpoke p q := by
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · unfold openSpoke
    rw [openSegment_symm]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport
