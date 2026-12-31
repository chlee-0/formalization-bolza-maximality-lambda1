/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBoundary
public import Bolza.PaperSkeleton.BersDraft.CutMeshDualDeletion
import Lean.Elab.Tactic.Omega

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEuler

open CutMeshBase CutMeshPrimal CutMeshDualTree CutMeshDualDeletion CutMeshBoundary

/-- Cutting the dual tree and one edge on each boundary circle leaves a
connected graph on all original vertices. -/
theorem capped_euler_le_two {v e f b : ℕ} (M : SurfaceMesh v e f b) :
    (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) ≤ 2 := by
  obtain ⟨removed, T⟩ := exists_dualTree M
  let kept : Finset (Fin e) := Finset.univ \ removed
  have hb : M.boundaryEdges ⊆ kept := by
    intro a ha
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => T.not_boundary a hm ha⟩
  have hc := preconnected_after_boundary M kept (preconnected_after_dualTree T) hb
  letI vertexNonempty : Nonempty (Fin v) := M.primalConnected.nonempty
  have hconnected : (primal M.ends (kept \ closingEdges M)).Connected :=
    SimpleGraph.Connected.mk hc
  have hv := card_vertices_le_card_labels_add_one (kept \ closingEdges M) hconnected
  have ht := T.card_faces
  have he : kept.card + removed.card = e := by
    simpa [kept] using Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ removed)
  have hs := Finset.card_sdiff_add_card_eq_card ((closingEdges_subset_boundary M).trans hb)
  rw [card_closingEdges] at hs
  simp only [Finset.card_univ, Fintype.card_fin] at ht
  omega

end Bolza.PaperSkeleton.BersDraft.CutMeshEuler
