/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleBoundaryLabels
public import Bolza.TorusSideHandleDualCochain

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleHandleLabels

open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshDualTree
open TorusSideHandleBoundaryLabels TorusSideHandleMeshCounts TorusSideHandlePrimalLabels
open TorusSideHandleSignedSlots TorusSideHandleDualCochain

variable {v e f : ℕ}

/-- Preserve the unit edge weight on a selected handle label while making
all oriented face sums zero. The primal and boundary labels have weight zero. -/
theorem exists_handle_label_weight (M : SurfaceMesh v e f 1) (O : SlotOrientation M)
    (hχ : (v : ℤ) - e + f = -1) :
    ∃ (dualEdges treeEdges : Finset (Fin e)) (a : Fin e) (w : Fin e → ℤ),
      DualTree M Finset.univ dualEdges ∧ RootedLabels M.ends ((M.cycle 0).vertex 0) Finset.univ treeEdges ∧
      a ∈ retained M dualEdges \ treeEdges ∧ a ∉ M.boundaryEdges ∧ w a = 1 ∧
      (∀ d ∈ treeEdges, w d = 0) ∧ (∀ d ∈ M.boundaryEdges, w d = 0) ∧ ∀ q, faceSum O w q = 0 := by
  obtain ⟨dualEdges, treeEdges, hdual, hsub, _, htree, hcard, hdis⟩ := exists_primal_dual_labels M hχ
  have hnonempty : (retained M dualEdges \ treeEdges).Nonempty := by
    apply Finset.card_pos.mp
    rw [hcard]
    exact Nat.zero_lt_succ 1
  obtain ⟨a, ha⟩ := hnonempty
  obtain ⟨haretained, hatree⟩ := Finset.mem_sdiff.mp ha
  have haBoundary : a ∉ M.boundaryEdges := Finset.disjoint_left.mp hdis ha
  let seed := singleWeight a 1
  have hseed (d : Fin e) (hd : d ∈ M.boundaryEdges) : seed d = 0 := by
    have hne : d ≠ a := fun h => haBoundary (h ▸ hd)
    exact if_neg hne
  obtain ⟨w, hw, hclosed⟩ := exists_closed_weight O hdual seed hseed
  have out_of_dual {d : Fin e} (hd : d ∈ retained M dualEdges) : d ∉ dualEdges := by
    change d ∈ (Finset.univ \ dualEdges) \ _ at hd
    exact (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).2
  refine ⟨dualEdges, treeEdges, a, w, hdual, htree, ha, haBoundary, ?_, ?_, ?_, hclosed⟩
  · rw [hw a (out_of_dual haretained)]
    exact if_pos rfl
  · intro d hd
    rw [hw d (out_of_dual (hsub hd))]
    have hne : d ≠ a := fun h => hatree (h ▸ hd)
    exact if_neg hne
  · intro d hd
    rw [hw d (fun hm => hdual.not_boundary d hm hd)]
    exact hseed d hd

end Bolza.TorusSideHandleHandleLabels
