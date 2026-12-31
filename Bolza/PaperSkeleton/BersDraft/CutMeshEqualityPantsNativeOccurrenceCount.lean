/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeEdgeGerm
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeHalfCount
import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeOccurrenceCount

open Set Filter Topology
open CutMeshExistRefinementPartition CutMeshExistSlotGerms CutMeshExistSlotHalves
open CutMeshExistSlotHeight
open CutMeshTriangleBoundary
open CutMeshEqualityPantsNativeEdgeGerm CutMeshEqualityPantsNativeHalfCount
open CutMeshEqualityPantsNativeHeight CutMeshEqualityPantsNativeRefinedVertex
open CutMeshEqualityPantsNativeContact CutMeshEqualityPantsNativeDescendantContact
open CutMeshEqualityPantsNativeEdgeSupport CutMeshEqualityPantsNativeSideConverse
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeRefinementBoundary
open ThinPartFanMeasure ThinPartNativeHalfspaces ThinPartTriangleSquare
open scoped UpperHalfPlane

/-- At an open point of a realized refined edge, a descendant
triangle contains the point exactly when it has that edge. -/
theorem descendant_mem_at_open_edge_iff (n : ℕ) {T S U : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n) (hU : U ∈ T.descendants n)
    {a b w : ℍ} (he : s(a, b) ∈ triangleEdges S) (hw : w ∈ openSpoke a b) :
    w ∈ U.region ↔ s(a, b) ∈ triangleEdges U := by
  have hspoke : w ∈ spoke a b := openSpoke_subset_spoke a b hw
  refine ⟨?_, fun h => edge_spoke_subset_region h hspoke⟩
  intro hmem
  by_cases hSU : S = U
  · exact hSU ▸ he
  have hd := NativeTriangle.descendant_det_ne hT hS
  have hmeet : w ∈ S.region ∩ U.region := ⟨edge_spoke_subset_region he hspoke, hmem⟩
  rcases distinct_descendants_contact n hT hS hU hSU with h | ⟨u, h, hu, _⟩ | ⟨p, q, h, hp, hq⟩
  · exact ((h ▸ hmeet) : w ∈ (∅ : Set ℍ)).elim
  · obtain rfl := mem_singleton_iff.mp (h ▸ hmeet)
    exact (vertex_not_mem_open_edge S hd hu he hw).elim
  · have heq := edge_eq_of_open_contact_with_side S hd hp he hw (h ▸ hmeet)
    exact heq.symm ▸ hq

open scoped Classical in
/-- An open point of a refined edge detects two incident native
triangles in a parent interior and one on the parent rim. -/
theorem descendant_edge_triangles_card (n : ℕ) {T S : NativeTriangle}
    (hT : determinant T.x T.y T.z ≠ 0) (hS : S ∈ T.descendants n)
    {a b w : ℍ} (he : s(a, b) ∈ triangleEdges S) (hw : w ∈ openSpoke a b) :
    Nat.card {U : T.descendants n // s(a, b) ∈ triangleEdges U.val} =
      if w ∈ interior T.region then 2 else 1 := by
  classical
  letI finiteDescendants : Finite (T.descendants n) :=
    (NativeTriangle.descendants_finite n T).to_subtype
  let e : {U : T.descendants n // s(a, b) ∈ triangleEdges U.val} ≃
      {U : T.descendants n // w ∈ U.val.region} :=
    Equiv.subtypeEquivRight fun U => (descendant_mem_at_open_edge_iff n hT hS U.property he hw).symm
  have hg (U : {U : T.descendants n // w ∈ U.val.region}) :=
    native_edge_germ U.val.val (NativeTriangle.descendant_det_ne hT U.val.property)
      ((descendant_mem_at_open_edge_iff n hT hS U.val.property he hw).mp U.property) hw
  let side (U : {U : T.descendants n // w ∈ U.val.region}) : Bool := Classical.choose (hg U)
  have hlocal (U : {U : T.descendants n // w ∈ U.val.region}) :
      ∀ᶠ u in 𝓝 w,
        (u ∈ U.val.val.region ↔ u ∈ closedHalf (edgeHeight a b ∘ coordinates) (side U)) ∧
        (u ∈ interior U.val.val.region ↔ u ∈ strictHalf (edgeHeight a b ∘ coordinates) (side U)) :=
    Classical.choose_spec (hg U)
  have hnear (i : Bool) : w ∈ closure (strictHalf (edgeHeight a b ∘ coordinates) i) :=
    openSpoke_mem_closure_strictHalf (edge_end_ne S (NativeTriangle.descendant_det_ne hT hS) he) hw i
  have hdis : Pairwise (fun U V : T.descendants n =>
      Disjoint (interior U.val.region) (interior V.val.region)) := by
    intro U V hne
    exact descendant_interiors_disjoint n T hT U.property V.property (fun hh => hne (Subtype.ext hh))
  rw [Nat.card_congr e]
  by_cases hi : w ∈ interior T.region
  · rw [if_pos hi]
    have hcover : (⋃ U : T.descendants n, U.val.region) ∈ 𝓝 w := by
      rw [NativeTriangle.descendants_cover n T]
      exact mem_interior_iff_mem_nhds.mp hi
    exact incident_card_two (fun U => (triangle_compact U.val.x U.val.y U.val.z).isClosed)
      hcover hdis side hlocal hnear
  · rw [if_neg hi]
    have hno : (⋃ U : T.descendants n, U.val.region) ∉ 𝓝 w := by
      rw [NativeTriangle.descendants_cover n T]
      exact fun hh => hi (mem_interior_iff_mem_nhds.mpr hh)
    exact incident_card_one_of_no_neighborhood (e ⟨⟨S, hS⟩, he⟩) hno hdis side hlocal hnear

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNativeOccurrenceCount
