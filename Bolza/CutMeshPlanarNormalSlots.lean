/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata
import Mathlib.Data.Finset.Card

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSlots

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata

variable {v e f b : ℕ} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

theorem exists_pair_slots {a : Fin e} (ha : a ∈ forestEdges M removed) :
    ∃ p q : Fin f × Fin 3, p ≠ q ∧
      ∀ r : Fin f × Fin 3, M.faceEdge r.1 r.2 = a ↔ r = p ∨ r = q := by
  have hc : (edgeSlots M.faceEdge a).card = 2 := by
    rw [M.slotCount, if_neg (mem_forestEdges.mp ha).2]
  obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp hc
  refine ⟨p, q, hpq, fun r => ?_⟩
  rw [← mem_edgeSlots M.faceEdge a r, he, Finset.mem_insert, Finset.mem_singleton]

variable {Y : Type} [TopologicalSpace Y] {K : CWComplex (univ : Set Y)}

theorem label_eq_of_open_side_meet (R : CellRealization K M)
    {p q : Fin f × Fin 3} {s t : EdgeDomain} (hs : s ∈ positiveWeights) (ht : t ∈ positiveWeights)
    (h : cutSide R removed p s = cutSide R removed q t) :
    M.faceEdge p.1 p.2 = M.faceEdge q.1 q.2 := by
  have hc := stratum_label_eq R (CellStratum.side p s hs) (CellStratum.side q t ht)
    (congrArg (cutPoint R removed) h)
  exact R.edgeCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp hc).2)

end Bolza.CutMeshPlanarNormalSlots
