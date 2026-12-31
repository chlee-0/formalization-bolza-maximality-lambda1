/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Compactness.Compact

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusClosedSectorCover

open Set

/-- A preconnected set covered by finitely many disjoint closed pieces
lies in the piece it meets. -/
theorem preconnected_subset_of_closed_cover {I X : Type} [Finite I] [TopologicalSpace X]
    (U : I → Set X) (hclosed : ∀ i, IsClosed (U i))
    (hdisjoint : Pairwise fun i j => Disjoint (U i) (U j))
    {P : Set X} (hP : IsPreconnected P) (hcover : P ⊆ ⋃ i, U i)
    (i : I) {x : X} (hx : x ∈ P) (hxi : x ∈ U i) : P ⊆ U i := by
  classical
  let V := ⋃ j : {j : I // j ≠ i}, U j.val
  have hV : IsClosed V := isClosed_iUnion_of_finite fun j => hclosed j.val
  have hUV : P ⊆ U i ∪ V := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (hcover hy)
    by_cases he : j = i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, he⟩, hj⟩)
  have hempty : P ∩ (U i ∩ V) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨_, hyi, hyV⟩
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hyV
    exact Set.disjoint_left.mp (hdisjoint (Ne.symm j.property)) hyi hyj
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hP (U i) V (hclosed i) hV hUV hempty with h | h
  · exact h
  · obtain ⟨j, hxj⟩ := mem_iUnion.mp (h hx)
    exact (Set.disjoint_left.mp (hdisjoint (Ne.symm j.property)) hxi hxj).elim

end Bolza.G4AnnulusClosedSectorCover
