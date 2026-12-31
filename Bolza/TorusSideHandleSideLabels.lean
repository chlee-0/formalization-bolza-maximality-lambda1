/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientEdgeCapComponents

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleSideLabels

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open HyperellipticQuotientEdgeCapComponents

/-- Every connected open member of a disjoint open partition is the full
component of any of its points. -/
theorem component_eq_partition_member {Y : Type*} [TopologicalSpace Y] {ι : Type*}
    (S : Set Y) (V : ι → Set Y) (hcover : (⋃ j, V j) = S)
    (hopen : ∀ j, IsOpen (V j)) (hconn : ∀ j, IsConnected (V j))
    (hdis : Pairwise (fun i j => Disjoint (V i) (V j))) {i : ι} {x : Y} (hx : x ∈ V i) :
    connectedComponentIn S x = V i := by
  classical
  have hsub (j : ι) : V j ⊆ S := hcover ▸ subset_iUnion V j
  have hxS : x ∈ S := hsub i hx
  let others := ⋃ j : {j : ι // j ≠ i}, V j.val
  have hopen' : IsOpen others := isOpen_iUnion fun j => hopen j.val
  have hd : Disjoint (V i) others := by
    apply Set.disjoint_left.mpr
    intro y hy hy'
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy'
    exact Set.disjoint_left.mp (hdis (fun h => j.property h.symm)) hy hj
  have hunion : S ⊆ V i ∪ others := by
    intro y hy
    have hy' : y ∈ ⋃ j, V j := hcover.symm ▸ hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp hy'
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, hji⟩, hj⟩)
  refine Subset.antisymm ?_ ((hconn i).isPreconnected.subset_connectedComponentIn hx (hsub i))
  rcases (isPreconnected_connectedComponentIn : IsPreconnected (connectedComponentIn S x)).subset_or_subset
    (hopen i) hopen' hd ((connectedComponentIn_subset S x).trans hunion) with hi | ho
  · exact hi
  · exact (Set.disjoint_left.mp hd hx (ho (mem_connectedComponentIn hxS))).elim

/-- The indexed open sides of an arbitrary separating cuff have exactly
two labels. Each label identifies the actual component of its anchor. -/
theorem exists_two_side_labels {X : Surface} {ι : Type*} (ξ : SimpleGeodesic X)
    (hsep : ¬ IsPreconnected (range ξ.path)ᶜ) (V : ι → Set X.carrier)
    (hcover : (⋃ j, V j) = (range ξ.path)ᶜ)
    (hopen : ∀ j, IsOpen (V j)) (hconn : ∀ j, IsConnected (V j))
    (hdis : Pairwise (fun i j => Disjoint (V i) (V j))) :
    ∃ (i j : ι) (x y : X.carrier), i ≠ j ∧ x ∈ V i ∧ y ∈ V j ∧
      connectedComponentIn (range ξ.path)ᶜ x = V i ∧
      connectedComponentIn (range ξ.path)ᶜ y = V j ∧ ∀ k : ι, k = i ∨ k = j := by
  obtain ⟨x, y, hx, hy, hxy, hxyCover⟩ := exists_two_cuff_components ξ hsep
  have hxV : x ∈ ⋃ k, V k := hcover.symm ▸ hx
  have hyV : y ∈ ⋃ k, V k := hcover.symm ▸ hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hxV
  obtain ⟨j, hj⟩ := mem_iUnion.mp hyV
  have hxComp := component_eq_partition_member _ V hcover hopen hconn hdis hi
  have hyComp := component_eq_partition_member _ V hcover hopen hconn hdis hj
  refine ⟨i, j, x, y, ?_, hi, hj, hxComp, hyComp, ?_⟩
  · intro he
    apply hxy
    rw [hxComp, hyComp, he]
  · intro k
    obtain ⟨z, hz⟩ := (hconn k).nonempty
    have hzS : z ∈ (range ξ.path)ᶜ := hcover ▸ mem_iUnion.mpr ⟨k, hz⟩
    rw [hxyCover, hxComp, hyComp] at hzS
    rcases hzS with hzI | hzJ
    · refine Or.inl ?_
      by_contra hne
      exact Set.disjoint_left.mp (hdis hne) hz hzI
    · refine Or.inr ?_
      by_contra hne
      exact Set.disjoint_left.mp (hdis hne) hz hzJ

end Bolza.TorusSideHandleSideLabels
