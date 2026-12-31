/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Connected.Basic

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistOpenPartition

open Set Topology

/-- The open preconnected parts of a disjoint open partition are the
connected components of the partitioned set. -/
theorem part_eq_connectedComponentIn {Y ι : Type*} [TopologicalSpace Y]
    (U : ι → Set Y) (hopen : ∀ i, IsOpen (U i)) (hconn : ∀ i, IsPreconnected (U i))
    (hdis : Pairwise (fun i j => Disjoint (U i) (U j))) {S : Set Y} (hS : (⋃ i, U i) = S)
    (i : ι) {y : Y} (hy : y ∈ U i) : U i = connectedComponentIn S y := by
  have hsub : U i ⊆ S := hS ▸ subset_iUnion U i
  let V := ⋃ j : {j : ι // j ≠ i}, U j.val
  have hV : IsOpen V := isOpen_iUnion fun j => hopen j.val
  have hd : Disjoint (U i) V := by
    apply Set.disjoint_left.mpr
    intro z hz hv
    obtain ⟨j, hj⟩ := mem_iUnion.mp hv
    exact Set.disjoint_left.mp (hdis j.property.symm) hz hj
  have hcover : S ⊆ U i ∪ V := by
    rw [← hS]
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp hz
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, h⟩, hj⟩)
  refine le_antisymm ((hconn i).subset_connectedComponentIn hy hsub) ?_
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union
    (hopen i) hV hd ((connectedComponentIn_subset _ _).trans hcover)
    ⟨y, mem_connectedComponentIn (hsub hy), hy⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistOpenPartition
