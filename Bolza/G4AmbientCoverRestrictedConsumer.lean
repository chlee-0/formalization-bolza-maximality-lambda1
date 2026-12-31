/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorNeighborhood
public import Bolza.G4AmbientCoverRestrictedPosition
import Bolza.G4AmbientJointDiskMinimumDisk
import Bolza.G4TorusSidesContactMinimum
import Bolza.G4TorusSidesDisjointStraightening

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AmbientCoverRestrictedConsumer

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.ClosedGeodesicsHomotopy
open HyperellipticQuotientG9SeparatorNeighborhood (AmbientBoundaryStraightening)
open G4AmbientCoverRestrictedPosition (RestrictedAmbientCoverBandRefinement)
open G4AmbientJointDiskMinimumDisk (disjoint_at_finite_minimum)
open G4TorusSidesContactMinimum (exists_contact_minimum)
open G4TorusSidesDisjointStraightening (exists_ambient_straightening_of_disjoint)

/-- The finite intersection minimum and disjoint straightening consume
only the source position of the embedded representative of the cuff. -/
theorem ambient_boundary_straightening_of_restricted_refinement {X : GenusTwo}
    (hBand : RestrictedAmbientCoverBandRefinement X.val) : AmbientBoundaryStraightening X := by
  classical
  intro x p ξ hp hh
  by_cases htrace : range p = range ξ.path
  · refine ⟨Homeomorph.refl _, ?_⟩
    change id '' range p = range ξ.path
    rwa [image_id]
  obtain ⟨H, hHclass, hqfin⟩ := hBand p ξ hp hh htrace
  let q := p.map H.continuous
  have hq : InjOn q {t : unitInterval | (t : ℝ) < 1} := by
    intro s hs t ht h
    exact hp hs ht (H.injective h)
  have hqξ : FreeHomotopic X.val q ξ.path :=
    ContinuousMap.HomotopicWith.trans (ContinuousMap.HomotopicWith.symm hHclass) hh
  obtain ⟨F, hclass, hr, hrfin, hmin⟩ :=
    exists_contact_minimum (X := X.val) (K := range ξ.path) q hq hqfin
  let r := q.map F.continuous
  have hrξ : FreeHomotopic X.val r ξ.path :=
    ContinuousMap.HomotopicWith.trans (ContinuousMap.HomotopicWith.symm hclass) hqξ
  have hrsep := disjoint_at_finite_minimum r ξ hr hrξ hrfin hmin
  obtain ⟨G, hG⟩ := exists_ambient_straightening_of_disjoint (X := X) (F (H x)) r ξ hr hrξ hrsep
  have hHtrace : H '' range p = range q := (range_comp H p).symm
  have hFtrace : F '' range q = range r := (range_comp F q).symm
  refine ⟨(H.trans F).trans G, ?_⟩
  change (G ∘ (F ∘ H)) '' range p = range ξ.path
  rw [Set.image_comp, Set.image_comp, hHtrace, hFtrace]
  exact hG

end Bolza.G4AmbientCoverRestrictedConsumer
