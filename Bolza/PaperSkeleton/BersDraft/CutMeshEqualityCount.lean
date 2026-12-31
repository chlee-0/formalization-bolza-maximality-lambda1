/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEuler
import Lean.Elab.Tactic.Omega

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityCount

open CutMeshBase CutMeshPrimal CutMeshDualTree CutMeshBoundary

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}
variable {removed : Finset (Fin e)}

theorem boundary_subset_after_dualTree (T : DualTree M Finset.univ removed) :
    M.boundaryEdges ⊆ Finset.univ \ removed := by
  intro a ha
  exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm => T.not_boundary a hm ha⟩

/-- In the capped Euler equality, deleting the dual-tree labels and one
closing label per boundary cycle leaves exactly a tree's worth of labels. -/
theorem retained_card_add_one (T : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2) :
    ((Finset.univ \ removed) \ closingEdges M).card + 1 = v := by
  have hremoved := T.card_faces
  simp only [Finset.card_univ, Fintype.card_fin] at hremoved
  have hrest := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ removed)
  simp only [Finset.card_univ, Fintype.card_fin] at hrest
  have hboundary := Finset.card_sdiff_add_card_eq_card
    ((closingEdges_subset_boundary M).trans (boundary_subset_after_dualTree T))
  rw [card_closingEdges] at hboundary
  omega

/-- No further label can be removed while preserving connectivity. This
form of minimality accounts for loops and parallel edges in the mesh. -/
theorem not_preconnected_after_extra_erasure (T : DualTree M Finset.univ removed)
    (hχ : (v : ℤ) - (e : ℤ) + (f : ℤ) + (b : ℤ) = 2)
    {a : Fin e} (ha : a ∈ (Finset.univ \ removed) \ closingEdges M) :
    ¬ (primal M.ends (((Finset.univ \ removed) \ closingEdges M).erase a)).Preconnected := by
  intro h
  letI vertexNonempty : Nonempty (Fin v) := M.primalConnected.nonempty
  have hcount := card_vertices_le_card_labels_add_one _ (SimpleGraph.Connected.mk h)
  rw [Finset.card_erase_of_mem ha] at hcount
  have htree := retained_card_add_one T hχ
  have ha' := Finset.card_pos.mpr ⟨a, ha⟩
  omega

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityCount
