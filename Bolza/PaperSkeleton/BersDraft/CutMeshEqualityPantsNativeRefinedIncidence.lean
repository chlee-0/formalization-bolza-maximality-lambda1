/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeDescendantContact
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeSupport
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedVertex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedIncidence

open Set
open ThinPartFanMeasure ThinPartTriangleSquare
open CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeChildSide
open CutMeshEqualityPantsNativeContact CutMeshEqualityPantsNativeDescendantContact
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeRefinedVertex
open CutMeshEqualityPantsNativeSideConverse CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsNativeRefinementBoundary CutMeshEqualityPantsNativeEdgeRefinement
open scoped UpperHalfPlane

theorem descendant_edges_eq_of_open_contact (n : ℕ) {T S U : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n) (hU : U ∈ T.descendants n)
    {a b p q w : ℍ} (hab : s(a, b) ∈ triangleEdges S) (hpq : s(p, q) ∈ triangleEdges U)
    (hw : w ∈ openSpoke a b) (hv : w ∈ openSpoke p q) : s(a, b) = s(p, q) := by
  have hdS := NativeTriangle.descendant_det_ne hT hS
  have hdU := NativeTriangle.descendant_det_ne hT hU
  by_cases he : S = U
  · subst U
    exact edge_eq_of_open_contact_with_side S hdS hpq hab hw (openSpoke_subset_spoke p q hv)
  have hm : w ∈ S.region ∩ U.region :=
    ⟨edge_spoke_subset_region hab (openSpoke_subset_spoke a b hw),
      edge_spoke_subset_region hpq (openSpoke_subset_spoke p q hv)⟩
  rcases distinct_descendants_contact n hT hS hU he with h | ⟨v, h, hvs, _⟩ | ⟨l, r, h, hl, hr⟩
  · exact ((h ▸ hm) : w ∈ (∅ : Set ℍ)).elim
  · obtain rfl := mem_singleton_iff.mp (h ▸ hm)
    exact (vertex_not_mem_open_edge S hdS hvs hab hw).elim
  · exact (edge_eq_of_open_contact_with_side S hdS hl hab hw (h ▸ hm)).trans
      (edge_eq_of_open_contact_with_side U hdU hr hpq hv (h ▸ hm)).symm

/-- A vertex from any descendant misses the open edges of every
descendant of the same parent at the same depth. -/
theorem descendant_vertex_not_mem_open_edge (n : ℕ) {T S U : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n) (hU : U ∈ T.descendants n)
    {a b w : ℍ} (hw : w ∈ vertexSet S) (he : s(a, b) ∈ triangleEdges U) :
    w ∉ openSpoke a b := by
  have hdS := NativeTriangle.descendant_det_ne hT hS
  have hdU := NativeTriangle.descendant_det_ne hT hU
  by_cases hEq : S = U
  · subst U
    exact vertex_not_mem_open_edge S hdS hw he
  intro hOpen
  have hm : w ∈ S.region ∩ U.region :=
    ⟨vertexSet_subset_region S hw, edge_spoke_subset_region he (openSpoke_subset_spoke a b hOpen)⟩
  rcases distinct_descendants_contact n hT hS hU hEq with h | ⟨v, h, _, hv⟩ | ⟨p, q, h, hp, hq⟩
  · exact ((h ▸ hm) : w ∈ (∅ : Set ℍ)).elim
  · obtain rfl := mem_singleton_iff.mp (h ▸ hm)
    exact vertex_not_mem_open_edge U hdU hv he hOpen
  · have heq := edge_eq_of_open_contact_with_side U hdU hq he hOpen (h ▸ hm)
    exact vertex_not_mem_open_edge S hdS hw hp ((openSpoke_eq_of_pair_eq heq).le hOpen)

/-- An open point of a descendant edge on a parent side forces the
whole edge into the prescribed subdivision of that side. -/
theorem descendant_edge_on_side_of_open_contact (n : ℕ) {T S : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n)
    {p q a b w : ℍ} (hpq : s(p, q) ∈ triangleEdges T) (he : s(a, b) ∈ triangleEdges S)
    (hw : w ∈ openSpoke a b) (hs : w ∈ spoke p q) :
    s(a, b) ∈ edgePairs n p q := by
  obtain ⟨ha, hb⟩ := edge_vertices he
  have hsub := NativeTriangle.descendant_region_subset hS
  obtain ⟨ha', hb'⟩ := endpoints_on_side_of_open_contact T hT hpq
    (hsub (vertexSet_subset_region S ha)) (hsub (vertexSet_subset_region S hb)) hw hs
  exact descendant_edge_on_parent_side n T S hT hS hpq he ha' hb'

/-- A descendant vertex on a parent side is an endpoint of its
prescribed subdivision. -/
theorem descendant_vertex_is_slot_endpoint (n : ℕ) {T S : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n)
    {p q w : ℍ} (hpq : s(p, q) ∈ triangleEdges T) (hw : w ∈ vertexSet S)
    (hs : w ∈ spoke p q) : ∃ a : ℍ, s(w, a) ∈ edgePairs n p q := by
  rw [← edgePairs_cover n p q] at hs
  obtain ⟨a, b, hab, hspoke⟩ := hs
  obtain ⟨U, hU, he⟩ := edgePairs_on_descendants n T hpq hab
  have hne := edge_end_ne U (NativeTriangle.descendant_det_ne hT hU) he
  have hs' : w ∈ ({a, b} : Set ℍ) := by
    by_contra hn
    exact descendant_vertex_not_mem_open_edge n hT hS hU hw he
      ((openSpoke_eq_sdiff hne).symm.le ⟨hspoke, hn⟩)
  rcases mem_insert_iff.mp hs' with h | h
  · exact ⟨b, h.symm ▸ hab⟩
  · have hbw : b = w := (mem_singleton_iff.mp h).symm
    have hba : s(b, a) ∈ edgePairs n p q := Sym2.eq_swap (a := a) (b := b) ▸ hab
    exact ⟨a, hbw ▸ hba⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeRefinedIncidence
