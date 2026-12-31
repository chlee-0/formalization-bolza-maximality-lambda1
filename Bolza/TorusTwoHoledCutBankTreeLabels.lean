/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutOpenedBanks
public import Bolza.TorusSideHandlePrimalLabels

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutBankTreeLabels

open Set SimpleGraph
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshPrimal
open TorusSideHandlePrimalLabels

variable {v e : ℕ}

private theorem edge_has_label {ends : Fin e → Sym2 (Fin v)} {kept : Finset (Fin e)}
    {G : SimpleGraph (Fin v)} (hG : G ≤ primal ends kept) (d : G.edgeSet) :
    ∃ a ∈ kept, ends a = d.val := by
  obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep d.val
  have heq : s(x, y) = d.val := hxy
  have hp : s(x, y) ∈ G.edgeSet := by
    rw [heq]
    exact d.property
  have hadj : G.Adj x y := by
    simpa only [mem_edgeSet] using hp
  obtain ⟨⟨a, ha, he⟩, _⟩ := primal_adj.mp (hG hadj)
  exact ⟨a, ha, he.trans heq⟩

/-- Choose labels for the spanning tree that preserve the prescribed
acyclic edges. At a parallel support edge use its prescribed label. -/
theorem exists_spanning_labels_with_forest {ends : Fin e → Sym2 (Fin v)}
    (kept bank : Finset (Fin e)) (hbank : bank ⊆ kept)
    (hconn : (primal ends kept).Connected) (hacyclic : (primal ends bank).IsAcyclic)
    (hinj : InjOn ends (↑bank : Set (Fin e))) (hdiag : ∀ a ∈ bank, ∀ x, ends a ≠ s(x, x))
    (root : Fin v) :
    ∃ D ⊆ kept, bank ⊆ D ∧ RootedLabels ends root Finset.univ D := by
  classical
  have hsub : primal ends bank ≤ primal ends kept := by
    intro x y h
    obtain ⟨⟨a, ha, he⟩, hn⟩ := primal_adj.mp h
    exact primal_adj.mpr ⟨⟨a, hbank ha, he⟩, hn⟩
  obtain ⟨G, hBG, hGK, ht⟩ := hconn.exists_isTree_le_of_le_of_isAcyclic hsub hacyclic
  letI : Fintype G.edgeSet := Fintype.ofFinite _
  let label (d : G.edgeSet) : Fin e :=
    if hd : ∃ a ∈ bank, ends a = d.val then Classical.choose hd
    else Classical.choose (edge_has_label hGK d)
  have hlabel (d : G.edgeSet) : label d ∈ kept ∧ ends (label d) = d.val := by
    unfold label
    split
    · rename_i h
      exact ⟨hbank (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
    · exact Classical.choose_spec (edge_has_label hGK d)
  have hi : Function.Injective label := by
    intro d s he
    exact Subtype.ext ((hlabel d).2.symm.trans ((congrArg ends he).trans (hlabel s).2))
  let D := Finset.univ.image label
  have hkeep : D ⊆ kept := by
    intro a ha
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp ha
    exact (hlabel d).1
  have hcontains : bank ⊆ D := by
    intro a ha
    obtain ⟨⟨x, y⟩, he⟩ := Quot.exists_rep (ends a)
    have hne : x ≠ y := fun h => hdiag a ha x (he.symm.trans (congrArg (fun t => s(x, t)) h.symm))
    have hG : ends a ∈ G.edgeSet := by
      rw [← he, mem_edgeSet]
      exact hBG (primal_adj.mpr ⟨⟨a, ha, he.symm⟩, hne⟩)
    let d : G.edgeSet := ⟨ends a, hG⟩
    let hd : ∃ b ∈ bank, ends b = d.val := ⟨a, ha, rfl⟩
    refine Finset.mem_image.mpr ⟨d, Finset.mem_univ _, ?_⟩
    unfold label
    rw [dif_pos hd]
    exact hinj (Classical.choose_spec hd).1 ha (Classical.choose_spec hd).2
  have hreach : G ≤ primal ends D := by
    intro x y h
    let d : G.edgeSet := ⟨s(x, y), by simpa only [mem_edgeSet] using h⟩
    exact primal_adj.mpr ⟨⟨label d, Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩,
      (hlabel d).2⟩, h.ne⟩
  refine ⟨D, hkeep, hcontains, ⟨Finset.mem_univ _, ?_, ?_, ?_⟩⟩
  · intro a _
    obtain ⟨⟨x, y⟩, h⟩ := Quot.exists_rep (ends a)
    exact ⟨x, Finset.mem_univ _, y, Finset.mem_univ _, h.symm⟩
  · intro x _
    exact SimpleGraph.Reachable.mono hreach (ht.connected.preconnected root x)
  · simpa [D, Finset.card_image_of_injective _ hi, Nat.card_eq_fintype_card] using
      (SimpleGraph.isTree_iff_connected_and_card.mp ht).2

end Bolza.TorusTwoHoledCutBankTreeLabels
