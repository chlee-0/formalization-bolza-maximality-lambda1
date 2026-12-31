/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.G4AmbientCoverRestrictedStraightening
import Bolza.G4EssentialTorusCutGeodesic
import Bolza.HyperellipticQuotientG9SeparatorNarrowNeighborhood

set_option autoImplicit false

namespace Bolza.HaasSusskindSeparatorFromPair

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open G4AmbientCoverRestrictedStraightening (ambient_boundary_straightening)
open G4EssentialTorusCutGeodesic (separating_of_ambient_rim)
open HyperellipticQuotientG9SeparatorCrossingPair (CrossingPair)
open HyperellipticQuotientG9SeparatorNarrowNeighborhood (narrowCommutatorNeighborhood)
open HyperellipticQuotientG9SeparatorNeighborhood (exists_essential_neighborhood_of_upstream)
open HyperellipticQuotientG9SeparatorStraightening
  (straighten_boundary disjoint_of_avoiding_representative)

/-- The rim of a narrow handle neighborhood straightens to a separator
that still avoids the specified nonseparating cuff. -/
theorem exists_separator_avoiding_of_pair {X : GenusTwo} (c : SimpleGeodesic X.val)
    (hn : IsPreconnected (range c.path)ᶜ) (P : CrossingPair X)
    (hd : Disjoint P.trace (range c.path)) :
    ∃ ξ : SimpleGeodesic X.val,
      (¬ IsPreconnected (range ξ.path)ᶜ) ∧ Disjoint (range c.path) (range ξ.path) := by
  have ho : IsOpen (range c.path)ᶜ := (isCompact_range c.path.continuous).isClosed.isOpen_compl
  have hP : P.trace ⊆ (range c.path)ᶜ := fun _ hp hc => disjoint_left.mp hd hp hc
  obtain ⟨N, hN, he⟩ := exists_essential_neighborhood_of_upstream P
    (narrowCommutatorNeighborhood X) ho hP
  obtain ⟨ξ, hξ⟩ := straighten_boundary N.boundary he N.embedded
  obtain ⟨E, hE⟩ := ambient_boundary_straightening X N.base N.boundary ξ N.embedded hξ
  have hs := separating_of_ambient_rim N ξ E hE
  have hne : range ξ.path ≠ range c.path := fun h => hs (h.symm ▸ hn)
  have havoid : Disjoint (range N.boundary) (range c.path) :=
    disjoint_left.mpr fun _ hp hc => hN (N.boundary_subset hp) hc
  exact ⟨ξ, hs, (disjoint_of_avoiding_representative ξ c N.boundary
    (ContinuousMap.HomotopicWith.symm hξ) havoid hne).symm⟩

end Bolza.HaasSusskindSeparatorFromPair
