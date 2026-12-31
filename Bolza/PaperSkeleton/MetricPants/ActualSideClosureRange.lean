/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.MetricPants.CutSideHomeomorph

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.MetricPants.ActualSideClosureRange

open Set Topology Model Theta
open MetricPants.CutPieceCover MetricPants.CutSideHomeomorph MetricPants.LiftedSides
open scoped UpperHalfPlane

private theorem range_forgetCut_eq_projected_closure (Y : Surface) (C : Set ℍ) :
    range (forgetCut Y C) = Y.projection '' closure C := by
  apply Subset.antisymm
  · rintro x ⟨p, hp⟩
    obtain ⟨u, rfl⟩ := cutProject_surjective Y C p
    exact ⟨u.val, u.property, (forgetCut_proj Y C u).symm.trans hp⟩
  · rintro x ⟨u, hu, hx⟩
    let v : closure C := ⟨u, hu⟩
    exact ⟨cutProject Y C v, (forgetCut_proj Y C v).trans hx⟩

private theorem projected_closure_eq (Y : Surface) (C : Set ℍ) [CompactSpace (CutPiece Y C)] :
    Y.projection '' closure C = closure (Y.projection '' C) := by
  have hClosed : IsClosed (Y.projection '' closure C) := by
    rw [← range_forgetCut_eq_projected_closure Y C]
    exact (isCompact_range (forgetCut_continuous Y C)).isClosed
  exact Subset.antisymm
    (image_closure_subset_closure_image (ClosedGeodesicsLoops.projection_continuous Y))
    (closure_minimal (image_mono subset_closure) hClosed)

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l} {b : Bool} {z : ℍ}

/-- The continuous image of the compact cut has the open side as a dense subset. -/
theorem forgetCut_range (hz : X.val.projection z ∈ D.side b)
    [CompactSpace (CutPiece X.val (piece X.val (D.side b) z))] :
    range (forgetCut X.val (piece X.val (D.side b) z)) = closure (D.side b) := by
  have hSide : X.val.projection '' piece X.val (D.side b) z = D.side b :=
    piece_projects hz (D.openSide b) (D.connectedSide b)
  calc
    _ = X.val.projection '' closure (piece X.val (D.side b) z) :=
      range_forgetCut_eq_projected_closure X.val _
    _ = closure (X.val.projection '' piece X.val (D.side b) z) :=
      projected_closure_eq X.val _
    _ = closure (D.side b) := congrArg closure hSide

end Bolza.PaperSkeleton.MetricPants.ActualSideClosureRange
