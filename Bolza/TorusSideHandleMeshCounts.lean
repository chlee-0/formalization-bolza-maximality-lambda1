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

namespace Bolza.TorusSideHandleMeshCounts

open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshBoundary
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshDualDeletion

variable {v e f : ℕ}

/-- Retain the primal labels after cut-open surgery along the dual tree
and after opening the unique boundary cycle. -/
def retained (M : SurfaceMesh v e f 1) (dualEdges : Finset (Fin e)) : Finset (Fin e) :=
  (Finset.univ \ dualEdges) \ closingEdges M

/-- The retained labels still connect all vertices and include the
boundary path. Euler characteristic minus one gives `v + 1` labels. -/
theorem retained_facts (M : SurfaceMesh v e f 1) {dualEdges : Finset (Fin e)}
    (T : DualTree M Finset.univ dualEdges) (hχ : (v : ℤ) - e + f = -1) :
    (primal M.ends (retained M dualEdges)).Connected ∧
      M.boundaryEdges \ closingEdges M ⊆ retained M dualEdges ∧
      (retained M dualEdges).card = v + 1 := by
  let kept : Finset (Fin e) := Finset.univ \ dualEdges
  have hboundary : M.boundaryEdges ⊆ kept :=
    fun a ha => Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, fun hd => T.not_boundary a hd ha⟩
  have hc := preconnected_after_boundary M kept (preconnected_after_dualTree T) hboundary
  letI vertexNonempty : Nonempty (Fin v) := M.primalConnected.nonempty
  refine ⟨SimpleGraph.Connected.mk hc, ?_, ?_⟩
  · intro a ha
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp ha
    exact Finset.mem_sdiff.mpr ⟨hboundary hb, hn⟩
  · have hdual := T.card_faces
    have hkept : kept.card + dualEdges.card = e := by
      simpa [kept] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ dualEdges)
    have hprimal := Finset.card_sdiff_add_card_eq_card ((closingEdges_subset_boundary M).trans hboundary)
    rw [card_closingEdges] at hprimal
    simp only [Finset.card_univ, Fintype.card_fin] at hdual
    change (kept \ closingEdges M).card = v + 1
    omega

/-- Keeping the whole opened boundary path in the primal tree ensures
that the two labels outside that tree are both interior labels. -/
theorem leftover_labels (M : SurfaceMesh v e f 1) {dualEdges treeEdges : Finset (Fin e)}
    (T : DualTree M Finset.univ dualEdges) (hχ : (v : ℤ) - e + f = -1)
    (htree : treeEdges ⊆ retained M dualEdges) (hcard : treeEdges.card + 1 = v)
    (hboundary : M.boundaryEdges \ closingEdges M ⊆ treeEdges) :
    (retained M dualEdges \ treeEdges).card = 2 ∧
      Disjoint (retained M dualEdges \ treeEdges) M.boundaryEdges := by
  have he := (retained_facts M T hχ).2.2
  have hcount := Finset.card_sdiff_add_card_eq_card htree
  constructor
  · omega
  · apply Finset.disjoint_left.mpr
    intro a ha hb
    obtain ⟨hretained, hn⟩ := Finset.mem_sdiff.mp ha
    change a ∈ (Finset.univ \ dualEdges) \ closingEdges M at hretained
    have hnoclose := (Finset.mem_sdiff.mp hretained).2
    exact hn (hboundary (Finset.mem_sdiff.mpr ⟨hb, hnoclose⟩))

end Bolza.TorusSideHandleMeshCounts
