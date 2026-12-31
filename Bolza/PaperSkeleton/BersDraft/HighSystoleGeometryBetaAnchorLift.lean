/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.PiecePathLift
public import Mathlib.Topology.Algebra.Module.LocallyConvex

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAnchorLift

open Set Model
open MetricPants.LiftedSides MetricPants.PiecePathLift
open scoped UpperHalfPlane

/-- From either open bank of a lift of the partition loop, lift a path in
the complement to a prescribed point on an old cuff. Both banks can use
the same prescribed point downstairs. -/
theorem exists_anchor_lift_in_component (X : Surface) {x : X.carrier}
    (p : Path x x) (hc : IsPreconnected (range p)ᶜ) {z : ℍ} {y : X.carrier}
    (hz : X.projection z ∉ range p) (hy : y ∉ range p) :
    ∃ v : ℍ, X.projection v = y ∧ v ∈ piece X (range p)ᶜ z := by
  letI surfaceLocal : LocallyPathConnectedSpace X.carrier :=
    ChartedSpace.locallyPathConnectedSpace ThinPartFermi.Plane X.carrier
  let S : Set X.carrier := (range p)ᶜ
  have hopen : IsOpen S := (isCompact_range p.continuous).isClosed.isOpen_compl
  have hz' : X.projection z ∈ S := hz
  have hy' : y ∈ S := hy
  have hconn : IsConnected S := ⟨⟨y, hy'⟩, hc⟩
  letI complementPathConnected : PathConnectedSpace S :=
    isPathConnected_iff_pathConnectedSpace.mp (hopen.isConnected_iff_isPathConnected.mp hconn)
  let a : S := ⟨X.projection z, hz'⟩
  let b : S := ⟨y, hy'⟩
  let q : Path a b := PathConnectedSpace.somePath a b
  obtain ⟨G, _, hG, hpiece⟩ := lift_in_piece X (S := S) hz' q
  refine ⟨G 1, ?_, hpiece 1⟩
  exact (hG 1).trans (congrArg (fun t : S => t.val) q.target)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaAnchorLift
