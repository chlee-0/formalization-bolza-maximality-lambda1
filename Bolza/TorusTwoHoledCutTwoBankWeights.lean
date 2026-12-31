/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutBankTreeLabels
public import Bolza.TorusSideHandleDualCochain
public import Bolza.PaperSkeleton.BersDraft.CutMeshDualDeletion
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityCount
import Lean.Elab.Tactic.Omega

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutTwoBankWeights

open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshBoundary
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshDualDeletion
open PaperSkeleton.BersDraft.CutMeshEqualityCount (boundary_subset_after_dualTree)
open TorusSideHandlePrimalLabels TorusSideHandleSignedSlots TorusSideHandleDualCochain
open TorusTwoHoledCutOpenedBanks TorusTwoHoledCutBankTreeLabels

variable {v e f : ℕ}

/-- Excluding both bank closing edges after dual deletion leaves two
interior labels outside the chosen primal tree. A unit weight on one of
them extends to a cocycle vanishing on the entire boundary. -/
theorem exists_two_bank_weight (M : SurfaceMesh v e f 2) (O : SlotOrientation M)
    (hχ : (v : ℤ) - e + f = -2) :
    ∃ (tree : Finset (Fin e)) (a : Fin e) (w : Fin e → ℤ),
      RootedLabels M.ends ((M.cycle 0).vertex 0) Finset.univ tree ∧ a ∉ tree ∧
      w a = 1 ∧ (∀ d ∈ tree, w d = 0) ∧
      (∀ d ∈ M.boundaryEdges, w d = 0) ∧ ∀ q, faceSum O w q = 0 := by
  obtain ⟨removed, R⟩ := exists_dualTree M
  let kept := Finset.univ \ removed
  let opened := kept \ closingEdges M
  let B := M.boundaryEdges \ closingEdges M
  have hb : M.boundaryEdges ⊆ kept := boundary_subset_after_dualTree R
  have hsub : B ⊆ opened := fun d hd =>
    Finset.mem_sdiff.mpr ⟨hb (Finset.mem_sdiff.mp hd).1, (Finset.mem_sdiff.mp hd).2⟩
  letI : Nonempty (Fin v) := M.primalConnected.nonempty
  have hc : (primal M.ends opened).Connected :=
    SimpleGraph.Connected.mk (preconnected_after_boundary M kept (preconnected_after_dualTree R) hb)
  obtain ⟨tree, ht, hbt, htree⟩ := exists_spanning_labels_with_forest opened B hsub hc
    (opened_banks_acyclic M) (opened_bank_labels_injective M)
    (fun _ h => opened_bank_no_loop M h) ((M.cycle 0).vertex 0)
  have hd := R.card_faces
  have hk : kept.card + removed.card = e := by
    simpa [kept] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ removed)
  have ho := Finset.card_sdiff_add_card_eq_card ((closingEdges_subset_boundary M).trans hb)
  rw [card_closingEdges] at ho
  change opened.card + 2 = kept.card at ho
  have hleft := Finset.card_sdiff_add_card_eq_card ht
  have htreeCard := htree.card_eq
  simp only [Finset.card_univ, Fintype.card_fin] at hd htreeCard
  have hp : (opened \ tree).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hp
  obtain ⟨hao, hat⟩ := Finset.mem_sdiff.mp ha
  have haB : a ∉ M.boundaryEdges := fun h =>
    hat (hbt (Finset.mem_sdiff.mpr ⟨h, (Finset.mem_sdiff.mp hao).2⟩))
  let seed := singleWeight a 1
  have hseed (d : Fin e) (hd : d ∈ M.boundaryEdges) : seed d = 0 := by
    have hne : d ≠ a := fun h => haB (h ▸ hd)
    simp only [seed, singleWeight, if_neg hne]
  obtain ⟨w, hw, hclosed⟩ := exists_closed_weight O R seed hseed
  have hkept {d : Fin e} (h : d ∈ opened) : d ∉ removed :=
    (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).2
  refine ⟨tree, a, w, htree, hat, ?_, ?_, ?_, hclosed⟩
  · simpa only [seed, singleWeight, if_pos rfl, if_true] using hw a (hkept hao)
  · intro d hd
    have hne : d ≠ a := fun he => hat (he ▸ hd)
    simpa only [seed, singleWeight, if_neg hne] using hw d (hkept (ht hd))
  · intro d hd
    rw [hw d (fun h => R.not_boundary d h hd)]
    exact hseed d hd

end Bolza.TorusTwoHoledCutTwoBankWeights
