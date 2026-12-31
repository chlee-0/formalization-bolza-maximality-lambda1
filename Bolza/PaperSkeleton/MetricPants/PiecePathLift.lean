/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.LiftedSides
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.PiecePathLift

open Set Topology Model ClosedGeodesicsLoops
open MetricPants.LiftedSides
open scoped UpperHalfPlane

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- Lift a path in the side from a chosen point of its inverse image. The
connected range of the lift stays in the chosen component. -/
theorem lift_in_piece (X : Surface) {S : Set X.carrier} {z : ℍ} (hz : X.projection z ∈ S)
    {y : S} (β : Path (⟨X.projection z, hz⟩ : S) y) :
    ∃ G : C(unitInterval, ℍ), G 0 = z ∧
      (∀ t, X.projection (G t) = (β t).val) ∧ ∀ t, G t ∈ piece X S z := by
  let p := β.map continuous_subtypeVal
  let cov := projection_covering X
  let G := cov.liftPath p.toContinuousMap z p.source
  have hzero : G 0 = z := cov.liftPath_zero p.toContinuousMap z p.source
  have hp (t : unitInterval) : X.projection (G t) = (β t).val :=
    congrFun (cov.liftPath_lifts p.toContinuousMap z p.source) t
  refine ⟨G, hzero, hp, fun t => ?_⟩
  refine (isPreconnected_range G.continuous).subset_connectedComponentIn
    ⟨0, hzero⟩ ?_ (mem_range_self t)
  rintro _ ⟨s, rfl⟩
  change X.projection (G s) ∈ S
  rw [hp s]
  exact (β s).property

set_option profiler true in
set_option trace.profiler true in
set_option trace.profiler.threshold 500 in
/-- Join two points in an open lifted component by a path in that component. -/
theorem joined_in_piece (X : Surface) {S : Set X.carrier} (hS : IsOpen S) {z u v : ℍ}
    (hz : X.projection z ∈ S) (hu : u ∈ piece X S z) (hv : v ∈ piece X S z) :
    JoinedIn (piece X S z) u v := by
  letI halfPlaneLocallyPathConnected : LocallyPathConnectedSpace ℍ :=
    (ThinPartFermi.homeomorph 1 one_ne_zero).locallyPathConnectedSpace
  exact ((piece_open hS).isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hz)).joinedIn u hu v hv

end Bolza.PaperSkeleton.MetricPants.PiecePathLift
