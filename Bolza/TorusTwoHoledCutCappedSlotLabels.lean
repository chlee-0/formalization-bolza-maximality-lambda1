/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutCappedParity
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCappedSlotLabels

open Set PaperSkeleton.BersDraft.CutMeshBase TorusTwoHoledCutCappedParity

variable {v e f b : ℕ}

/-- The edge label of a triangle slot or of the added cap slot. -/
def slotLabel (M : SurfaceMesh v e f b) : CappedSlots M → Fin e
  | .inl p => M.faceEdge p.1 p.2
  | .inr p => (M.cycle p.1).edge p.2

private theorem cap_label_injective (M : SurfaceMesh v e f b) :
    Function.Injective (fun p : Σ i : Fin b, Fin ((M.cycle i).length + 1) =>
      (M.cycle p.1).edge p.2) := by
  rintro ⟨i, j⟩ ⟨k, l⟩ h
  by_cases hik : i = k
  · subst k
    obtain rfl := (M.cycle i).edge_injective h
    rfl
  · exact (Set.disjoint_left.mp (M.cycleEdges hik)
      (mem_range_self j) ⟨l, h.symm⟩).elim

private theorem card_triangle_fibre (M : SurfaceMesh v e f b) (a : Fin e) :
    Nat.card {p : Fin f × Fin 3 // M.faceEdge p.1 p.2 = a} =
      if a ∈ M.boundaryEdges then 1 else 2 := by
  let E : {p : Fin f × Fin 3 // M.faceEdge p.1 p.2 = a} ≃ edgeSlots M.faceEdge a :=
    Equiv.subtypeEquivRight (fun p => (mem_edgeSlots M.faceEdge a p).symm)
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe, M.slotCount]

private theorem card_cap_fibre (M : SurfaceMesh v e f b) (a : Fin e) :
    Nat.card {p : Σ i : Fin b, Fin ((M.cycle i).length + 1) // (M.cycle p.1).edge p.2 = a} =
      if a ∈ M.boundaryEdges then 1 else 0 := by
  by_cases ha : a ∈ M.boundaryEdges
  · rw [if_pos ha]
    obtain ⟨q, j, h⟩ := (M.boundaryCover a).mp ha
    refine Nat.card_eq_one_iff_exists.mpr ⟨⟨⟨q, j⟩, h⟩, fun p => Subtype.ext ?_⟩
    exact cap_label_injective M (p.property.trans h.symm)
  · rw [if_neg ha]
    letI emptyCapFibre :
        IsEmpty {p : Σ i : Fin b, Fin ((M.cycle i).length + 1) // (M.cycle p.1).edge p.2 = a} :=
      ⟨fun p => ha ((M.boundaryCover a).mpr ⟨p.val.1, p.val.2, p.property⟩)⟩
    exact Nat.card_of_isEmpty

/-- Every edge has two slots after capping. An interior edge already has
two triangle slots, and a boundary edge has one triangle slot and one cap slot. -/
theorem card_capped_fibre (M : SurfaceMesh v e f b) (a : Fin e) :
    Nat.card {p : CappedSlots M // slotLabel M p = a} = 2 := by
  rw [Nat.card_congr (Equiv.subtypeSum (p := fun p : CappedSlots M => slotLabel M p = a)),
    Nat.card_sum]
  change Nat.card {p : Fin f × Fin 3 // M.faceEdge p.1 p.2 = a} +
    Nat.card {p : Σ i : Fin b, Fin ((M.cycle i).length + 1) // (M.cycle p.1).edge p.2 = a} = 2
  rw [card_triangle_fibre, card_cap_fibre]
  split <;> rfl

/-- Enumerate the two slots over each edge by the Boolean coordinate,
keeping the original edge labels. -/
theorem exists_labelled_slots (M : SurfaceMesh v e f b) :
    ∃ E : (Fin e × Bool) ≃ CappedSlots M,
      ∀ p, p.1 = slotLabel M (E p) := by
  let fibre (a : Fin e) := {p : CappedSlots M // slotLabel M p = a}
  let F (a : Fin e) : Bool ≃ fibre a :=
    (finTwoEquiv : Fin 2 ≃ Bool).symm.trans
      (Finite.equivFinOfCardEq (card_capped_fibre M a)).symm
  let E := ((Equiv.sigmaEquivProdOfEquiv fun a => (F a).symm).symm).trans
    (Equiv.sigmaFiberEquiv (slotLabel M))
  refine ⟨E, fun p => ?_⟩
  change p.1 = slotLabel M (F p.1 p.2).val
  exact (F p.1 p.2).property.symm

end Bolza.TorusTwoHoledCutCappedSlotLabels
