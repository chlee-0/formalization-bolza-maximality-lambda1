/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutMeshCore
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutMeshBanks

open Set Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics PaperSkeleton.ClosedGeodesicsLoops
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder (Radial center)
open TorusTwoHoledCutPieces TorusTwoHoledCutMeshCore

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}

private theorem core_ne_univ (A : TwoCollars c₀ α) : core A ≠ univ := by
  intro hu
  let p : Radial × UnitAddCircle := (center, 0)
  let x := (A.chart 0 p).val
  have hx : x ∈ core A := hu.symm ▸ mem_univ x
  have hp : |p.1.val| < (1 : ℝ) := by
    change |(0 : ℝ)| < 1
    norm_num
  exact hx (mem_iUnion.mpr ⟨0, p, hp, rfl⟩)

/-- A compact piece without a bank would be both open and closed in the
original connected surface. The removed collar forbids that. -/
theorem boundaryCount_pos (D : Pieces c₀ α) (k : Fin D.count) :
    0 < boundaryCount D.incident k := by
  apply Nat.card_pos_iff.mpr
  refine ⟨?_, inferInstance⟩
  by_contra hnone
  have he : D.piece k = interior (D.piece k) := by
    refine Subset.antisymm ?_ interior_subset
    intro x hx
    by_contra hnot
    have hb : x ∈ D.piece k \ interior (D.piece k) := ⟨hx, hnot⟩
    rw [D.pieceBoundary] at hb
    obtain ⟨q, _⟩ := mem_iUnion.mp hb
    exact hnone ⟨q⟩
  letI surfaceConnected : ConnectedSpace S.val.carrier :=
    (projection_surjective S.val).connectedSpace (projection_continuous S.val)
  have ho : IsOpen (D.piece k) := he.symm ▸ isOpen_interior
  have hf : IsClosed (D.piece k) := (D.pieceCompact k).isClosed
  have hall := IsClopen.eq_univ ⟨hf, ho⟩ (D.pieceConnected k).nonempty
  have hsub : D.piece k ⊆ core D.collars := by
    rw [← D.compactCover]
    exact fun x hx => mem_iUnion.mpr ⟨k, hx⟩
  rw [hall] at hsub
  exact core_ne_univ D.collars (eq_univ_of_univ_subset hsub)

end Bolza.TorusTwoHoledCutMeshBanks
