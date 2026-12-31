/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.G4TorusSidesBoundary
import Bolza.HyperellipticQuotientG9SeparatorSideTransport

noncomputable section
set_option autoImplicit false

namespace Bolza.G4EssentialTorusCutGeodesic

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open HyperellipticQuotientG9SeparatorCrossingPair
open HyperellipticQuotientG9SeparatorNeighborhood
open HyperellipticQuotientG9SeparatorSideTransport G4TorusSidesBoundary

variable {X : GenusTwo}

/-- The original marked interior and a point in its exterior give
distinct components after ambient straightening. -/
theorem separating_of_ambient_rim {P : CrossingPair X} (N : SpineNeighborhood P)
    (ξ : SimpleGeodesic X.val) (E : X.val.carrier ≃ₜ X.val.carrier)
    (hE : E '' range N.boundary = range ξ.path) :
    ¬ IsPreconnected (range ξ.path)ᶜ := by
  obtain ⟨y, hy⟩ := boundary_outside_nonempty N
  have hx : P.center ∈ interior N.region := N.contains (Or.inl P.center_mem.1)
  have hx' : P.center ∈ (range N.boundary)ᶜ := by rw [boundary_complement N]; exact Or.inl hx
  have hy' : y ∈ (range N.boundary)ᶜ := by rw [boundary_complement N]; exact Or.inr hy
  exact separating_of_transported_components E hE hx' hy' (boundary_anchors_distinct N hy)

end Bolza.G4EssentialTorusCutGeodesic
