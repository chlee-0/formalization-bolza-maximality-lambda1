/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AmbientCoverRestrictedConsumer
import Bolza.G4AmbientCoverRestrictedRefinement

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverRestrictedStraightening

open PaperSkeleton.Model
open HyperellipticQuotientG9SeparatorNeighborhood (AmbientBoundaryStraightening)
open G4AmbientCoverRestrictedRefinement (restricted_ambient_cover_band_refinement)
open G4AmbientCoverRestrictedConsumer (ambient_boundary_straightening_of_restricted_refinement)

/-- The existing ambient straightening statement follows with the
restricted finite position proved from the representative bicollar. -/
theorem ambient_boundary_straightening (X : GenusTwo) : AmbientBoundaryStraightening X :=
  ambient_boundary_straightening_of_restricted_refinement
    (restricted_ambient_cover_band_refinement X.val)

end Bolza.G4AmbientCoverRestrictedStraightening
