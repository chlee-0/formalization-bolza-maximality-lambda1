/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorNeighborhood
import Bolza.HyperellipticQuotientEdgeCapComponents

@[expose] public section

set_option autoImplicit false

namespace Bolza.G4TorusSidesBoundary

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open HyperellipticQuotientG9SeparatorCrossingPair
open HyperellipticQuotientG9SeparatorNeighborhood
open HyperellipticQuotientG9SeparatorSideTransport
open HyperellipticQuotientG9SeparatorTorusSides

variable {X : GenusTwo} {P : CrossingPair X}

/-- Off the actual boundary, every point is either inside or outside the
closed neighborhood. -/
theorem boundary_complement (N : SpineNeighborhood P) :
    (range N.boundary)ᶜ = interior N.region ∪ N.regionᶜ := by
  rw [N.frontier_eq, compl_frontier_eq_union_interior, interior_compl,
    N.compact.isClosed.closure_eq]

theorem boundary_outside_nonempty (N : SpineNeighborhood P) :
    N.regionᶜ.Nonempty := by
  apply nonempty_compl.mpr
  intro h
  have hz : N.boundary 0 ∈ frontier N.region := N.frontier_eq ▸ mem_range_self 0
  rw [h, frontier_univ] at hz
  exact hz

private theorem inside_outside_disjoint (N : SpineNeighborhood P) :
    Disjoint (interior N.region) N.regionᶜ :=
  disjoint_left.mpr fun _ hi ho => ho (interior_subset hi)

private theorem component_inside_or_outside (N : SpineNeighborhood P) (x : X.val.carrier) :
    connectedComponentIn (range N.boundary)ᶜ x ⊆ interior N.region ∨
      connectedComponentIn (range N.boundary)ᶜ x ⊆ N.regionᶜ :=
  isPreconnected_connectedComponentIn.subset_or_subset isOpen_interior
    N.compact.isClosed.isOpen_compl (inside_outside_disjoint N)
    ((connectedComponentIn_subset _ _).trans (boundary_complement N).subset)

theorem boundary_anchors_distinct (N : SpineNeighborhood P) {y : X.val.carrier}
    (hy : y ∈ N.regionᶜ) :
    connectedComponentIn (range N.boundary)ᶜ P.center ≠
      connectedComponentIn (range N.boundary)ᶜ y := by
  have hx := N.contains (show P.center ∈ P.trace from Or.inl P.center_mem.1)
  have hxc := mem_connectedComponentIn
    (show P.center ∈ (range N.boundary)ᶜ from (boundary_complement N).symm ▸ Or.inl hx)
  have hyc := mem_connectedComponentIn
    (show y ∈ (range N.boundary)ᶜ from (boundary_complement N).symm ▸ Or.inr hy)
  intro he
  rcases component_inside_or_outside N P.center with hi | ho
  · exact disjoint_left.mp (inside_outside_disjoint N) (hi (he.symm ▸ hyc)) hy
  · exact disjoint_left.mp (inside_outside_disjoint N) hx (ho hxc)

private theorem cuff_cover_at_two_anchors (ξ : SimpleGeodesic X.val)
    {x y : X.val.carrier} (hx : x ∈ (range ξ.path)ᶜ) (hy : y ∈ (range ξ.path)ᶜ)
    (hne : connectedComponentIn (range ξ.path)ᶜ x ≠ connectedComponentIn (range ξ.path)ᶜ y)
    (hsep : ¬ IsPreconnected (range ξ.path)ᶜ) :
    (range ξ.path)ᶜ =
      connectedComponentIn (range ξ.path)ᶜ x ∪ connectedComponentIn (range ξ.path)ᶜ y := by
  obtain ⟨z, _, _, hcover⟩ :=
    HyperellipticQuotientEdgeCapComponents.exists_opposite_cuff_component ξ hsep hx
  have hym := hy
  rw [hcover] at hym
  rcases hym with hyx | hyz
  · exact (hne (connectedComponentIn_eq hyx)).elim
  · exact hcover.trans (congrArg (connectedComponentIn (range ξ.path)ᶜ x ∪ ·)
      (connectedComponentIn_eq hyz))

/-- Once the embedded boundary is carried to a geodesic, its interior
and exterior are exactly the two components, with the first marked
by the original crossing. -/
theorem boundary_components_of_ambient (N : SpineNeighborhood P)
    (ξ : SimpleGeodesic X.val) (E : X.val.carrier ≃ₜ X.val.carrier)
    (hE : E '' range N.boundary = range ξ.path) :
    ∃ y ∈ N.regionᶜ,
      connectedComponentIn (range N.boundary)ᶜ P.center = interior N.region ∧
      connectedComponentIn (range N.boundary)ᶜ y = N.regionᶜ := by
  obtain ⟨y, hy⟩ := boundary_outside_nonempty N
  have hx := N.contains (show P.center ∈ P.trace from Or.inl P.center_mem.1)
  have hxoff : P.center ∈ (range N.boundary)ᶜ := (boundary_complement N).symm ▸ Or.inl hx
  have hyoff : y ∈ (range N.boundary)ᶜ := (boundary_complement N).symm ▸ Or.inr hy
  have hne := boundary_anchors_distinct N hy
  have hsep := separating_of_transported_components E hE hxoff hyoff hne
  have hcompl : E '' (range N.boundary)ᶜ = (range ξ.path)ᶜ := by
    rw [image_compl_eq E.bijective, hE]
  have hcover := cuff_cover_at_two_anchors ξ
    (hcompl ▸ mem_image_of_mem E hxoff) (hcompl ▸ mem_image_of_mem E hyoff)
    (different_complement_components E hE hxoff hyoff hne) hsep
  rw [← image_complement_component E hE hxoff, ← image_complement_component E hE hyoff,
    ← image_union, ← hcompl] at hcover
  have hc := Set.image_injective.mpr E.injective hcover
  have hleft : connectedComponentIn (range N.boundary)ᶜ P.center ⊆ interior N.region := by
    rcases component_inside_or_outside N P.center with hi | ho
    · exact hi
    · exact (disjoint_left.mp (inside_outside_disjoint N) hx
        (ho (mem_connectedComponentIn hxoff))).elim
  have hright : connectedComponentIn (range N.boundary)ᶜ y ⊆ N.regionᶜ := by
    rcases component_inside_or_outside N y with hi | ho
    · exact (disjoint_left.mp (inside_outside_disjoint N) (hi (mem_connectedComponentIn hyoff))
        hy).elim
    · exact ho
  refine ⟨y, hy, Subset.antisymm hleft ?_, Subset.antisymm hright ?_⟩
  · intro z hz
    have hz' : z ∈ (range N.boundary)ᶜ := (boundary_complement N).symm ▸ Or.inl hz
    rcases hc ▸ hz' with h | h
    · exact h
    · exact (disjoint_left.mp (inside_outside_disjoint N) hz (hright h)).elim
  · intro z hz
    have hz' : z ∈ (range N.boundary)ᶜ := (boundary_complement N).symm ▸ Or.inr hz
    rcases hc ▸ hz' with h | h
    · exact (disjoint_left.mp (inside_outside_disjoint N) (hleft h) hz).elim
    · exact h

/-- The known torus model is already the closure on the marked side.
The other model concerns the closure of the actual exterior. -/
theorem torus_sides_of_exterior_model (N : SpineNeighborhood P)
    (ξ : SimpleGeodesic X.val) (E : X.val.carrier ≃ₜ X.val.carrier)
    (hE : E '' range N.boundary = range ξ.path)
    (hmodel : TorusModel (X := X) (closure N.regionᶜ)) :
    Nonempty (TorusSides (X := X) (range N.boundary)) := by
  obtain ⟨y, hy, hleft, hright⟩ := boundary_components_of_ambient N ξ E hE
  have hx := N.contains (show P.center ∈ P.trace from Or.inl P.center_mem.1)
  refine ⟨{
    anchor := fun b => if b then y else P.center
    off := ?_
    distinct := ?_
    cover := ?_
    torus := ?_ }⟩
  · intro b
    rw [boundary_complement N]
    cases b
    · exact Or.inl hx
    · exact Or.inr hy
  · exact boundary_anchors_distinct N hy
  · change connectedComponentIn (range N.boundary)ᶜ P.center ∪
      connectedComponentIn (range N.boundary)ᶜ y = (range N.boundary)ᶜ
    rw [hleft, hright, boundary_complement N]
  · intro b
    cases b
    · change TorusModel (X := X) (closure (connectedComponentIn (range N.boundary)ᶜ P.center))
      rw [hleft, N.denseInterior]
      exact N.torus
    · change TorusModel (X := X) (closure (connectedComponentIn (range N.boundary)ᶜ y))
      rwa [hright]

end Bolza.G4TorusSidesBoundary
