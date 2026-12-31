/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideSlots
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeMidpoint

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideCounts

open Set Topology
open CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeRefinedIncidence
open CutMeshEqualityPantsNativeEdgeRefinement CutMeshEqualityPantsNativeMidpoint
open CutMeshEqualityPantsNativeRefinementBoundary CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeSideSlots CutMeshEqualityPantsRefinedCWStrata
open ThinPartFanMeasure ThinPartFanTriangles ThinPartNativeHalfspaces ThinPartTriangleSquare
open HyperellipticMidpoint
open scoped UpperHalfPlane

private theorem boundary_mem_side {T : NativeTriangle} (hT : determinant T.x T.y T.z ≠ 0)
    {w : ℍ} (hw : w ∈ T.region) (hi : w ∉ interior T.region) :
    ∃ p q : ℍ, s(p, q) ∈ triangleEdges T ∧ w ∈ spoke p q := by
  have h : w ∈ triangle T.x T.y T.z \ interior (triangle T.x T.y T.z) := ⟨hw, hi⟩
  rw [triangle_sdiff_interior_eq_spokes _ _ _ hT] at h
  rcases h with h | h | h
  · exact ⟨T.x, T.y, nativeSidePair_mem T 0, h⟩
  · exact ⟨T.y, T.z, nativeSidePair_mem T 1, h⟩
  · exact ⟨T.z, T.x, nativeSidePair_mem T 2, (spoke_symm T.x T.z).le h⟩

/-- The parent rim case of the incidence count is exactly membership
in one of the prescribed parent-side refinements. -/
theorem notMem_interior_iff_refined_parent_side (n : ℕ) {T S : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n)
    {a b w : ℍ} (he : s(a, b) ∈ triangleEdges S) (hw : w ∈ openSpoke a b) :
    w ∉ interior T.region ↔
      ∃ p q : ℍ, s(p, q) ∈ triangleEdges T ∧ s(a, b) ∈ edgePairs n p q := by
  have hspoke := openSpoke_subset_spoke a b hw
  constructor
  · intro hi
    have hm := NativeTriangle.descendant_region_subset hS (edge_spoke_subset_region he hspoke)
    obtain ⟨p, q, hp, hwp⟩ := boundary_mem_side hT hm hi
    exact ⟨p, q, hp, descendant_edge_on_side_of_open_contact n hT hS hp he hw hwp⟩
  · rintro ⟨p, q, hp, hpq⟩
    have hwp : w ∈ spoke p q := (edgePairs_cover n p q).le ⟨a, b, hpq, hspoke⟩
    exact fun hi => Set.disjoint_left.mp (edge_disjoint_triangle_interior hT hp) hwp hi

theorem midpoint_mem_openSpoke (a b : ℍ) : HyperellipticMidpoint.midpoint a b ∈ openSpoke a b := by
  obtain ⟨t, h₀, h₁, he⟩ := midpoint_affine a b
  change coordinates (HyperellipticMidpoint.midpoint a b) ∈ openSegment ℝ (coordinates a) (coordinates b)
  rw [openSegment_eq_image]
  exact ⟨t, ⟨h₀, h₁⟩, he.symm⟩

open scoped Classical in
/-- Counts actual descendant triangle-side slots. Parent-side
subedges occur once and every other realized refined edge twice. -/
theorem descendant_side_slots_card_of_parent_refinement (n : ℕ) {T S : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n)
    {a b : ℍ} (he : s(a, b) ∈ triangleEdges S) :
    Nat.card (DescendantSideSlots T n s(a, b)) =
      if ∃ p q : ℍ, s(p, q) ∈ triangleEdges T ∧ s(a, b) ∈ edgePairs n p q then 1 else 2 := by
  have hw := midpoint_mem_openSpoke a b
  have hiff := notMem_interior_iff_refined_parent_side n hT hS he hw
  rw [descendant_edge_side_slots_card n hT hS he hw]
  by_cases hi : HyperellipticMidpoint.midpoint a b ∈ interior T.region
  · rw [if_pos hi, if_neg (fun h => hiff.mpr h hi)]
  · rw [if_neg hi, if_pos (hiff.mp hi)]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeSideCounts
