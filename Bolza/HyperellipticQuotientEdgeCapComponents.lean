/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSingleCuff
import all Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientCuffComponents
import Bolza.PaperSkeleton.ClosedGeodesicsLoops

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientEdgeCapComponents

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.BersDraft.HyperellipticQuotientSingleCuff
open PaperSkeleton.BersDraft.HyperellipticQuotientCuffComponents

/-- The positive and negative parts of the actual cuff strip select
the two components of the separating cuff's complement. -/
theorem exists_two_cuff_components {X : Surface} (ξ : SimpleGeodesic X)
    (hsep : ¬ IsPreconnected (range ξ.path)ᶜ) :
    ∃ p q : X.carrier, p ∈ (range ξ.path)ᶜ ∧ q ∈ (range ξ.path)ᶜ ∧
      connectedComponentIn (range ξ.path)ᶜ p ≠ connectedComponentIn (range ξ.path)ᶜ q ∧
      (range ξ.path)ᶜ =
        connectedComponentIn (range ξ.path)ᶜ p ∪ connectedComponentIn (range ξ.path)ᶜ q := by
  letI : LocallyConnectedSpace X.carrier :=
    ChartedSpace.locallyConnectedSpace ThinPartFermi.Plane X.carrier
  letI : ConnectedSpace X.carrier :=
    (projection_surjective X).connectedSpace (projection_continuous X)
  obtain ⟨A⟩ := exists_cuffStrip ξ
  obtain ⟨p, hp⟩ := (stripSide_connected A false).nonempty
  obtain ⟨q, hq⟩ := (stripSide_connected A true).nonempty
  have hclosed := (isCompact_range ξ.path.continuous).isClosed
  have hcover := covered_by_two_components hclosed ⟨ξ.path 0, mem_range_self _⟩
    (stripTube_open A) (trace_subset_stripTube A) (stripTube_compl_subset A)
    (stripSide_connected A false) (stripSide_connected A true)
    (stripSide_subset_compl A false) (stripSide_subset_compl A true) hp hq
  refine ⟨p, q, stripSide_subset_compl A false hp, stripSide_subset_compl A true hq, ?_, hcover⟩
  intro he
  apply hsep
  rw [hcover, he, union_self]
  exact isPreconnected_connectedComponentIn

/-- A marked point off the separator can designate the first of
the two components without choosing a new cut or new curve. -/
theorem exists_opposite_cuff_component {X : Surface} (ξ : SimpleGeodesic X)
    (hsep : ¬ IsPreconnected (range ξ.path)ᶜ) {w : X.carrier} (hw : w ∈ (range ξ.path)ᶜ) :
    ∃ v ∈ (range ξ.path)ᶜ,
      connectedComponentIn (range ξ.path)ᶜ w ≠ connectedComponentIn (range ξ.path)ᶜ v ∧
      (range ξ.path)ᶜ =
        connectedComponentIn (range ξ.path)ᶜ w ∪ connectedComponentIn (range ξ.path)ᶜ v := by
  obtain ⟨p, q, hp, hq, hne, hcover⟩ := exists_two_cuff_components ξ hsep
  have hm := hw
  rw [hcover] at hm
  rcases hm with hm | hm
  · have he : connectedComponentIn (range ξ.path)ᶜ p = connectedComponentIn (range ξ.path)ᶜ w :=
      connectedComponentIn_eq hm
    exact ⟨q, hq, fun h => hne (he.trans h),
      hcover.trans (congrArg (· ∪ connectedComponentIn (range ξ.path)ᶜ q) he)⟩
  · have he : connectedComponentIn (range ξ.path)ᶜ q = connectedComponentIn (range ξ.path)ᶜ w :=
      connectedComponentIn_eq hm
    refine ⟨p, hp, fun h => hne.symm (he.trans h), ?_⟩
    exact hcover.trans ((union_comm _ _).trans (congrArg (· ∪ connectedComponentIn (range ξ.path)ᶜ p) he))

end Bolza.HyperellipticQuotientEdgeCapComponents
