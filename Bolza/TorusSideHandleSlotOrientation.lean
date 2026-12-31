/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleFaceRamps
import Mathlib.Data.Finset.Card

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleSlotOrientation

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open TorusSideHandleFaceRamps TorusSideHandleSignedSlots
open scoped BigOperators

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

/-- The sign from the face order and its attaching map to the edge. -/
def faceSlotSign (R : CellRealization K M) (sense : Fin f → ℤ) (p : Fin f × Fin 3) : ℤ :=
  sense p.1 * attachingDirection (R.edgeParameter p.1 p.2)

/-- It suffices to compare the directions of the two occurrences of each
interior edge in the given oriented realization. -/
theorem exists_slotOrientation_of_paired_slots (R : CellRealization K M) (sense : Fin f → ℤ)
    (hsense : ∀ q, sense q ^ 2 = 1)
    (hpaired : ∀ a ∉ M.boundaryEdges, ∀ p q : Fin f × Fin 3,
      p ∈ edgeSlots M.faceEdge a → q ∈ edgeSlots M.faceEdge a → p ≠ q →
      faceSlotSign R sense p + faceSlotSign R sense q = 0) :
    ∃ O : SlotOrientation M, ∀ p, O.sign p = faceSlotSign R sense p := by
  refine ⟨⟨faceSlotSign R sense, ?_, ?_⟩, fun _ => rfl⟩
  · intro p
    rw [faceSlotSign, mul_pow, hsense, attachingDirection_sq, one_mul]
  · intro a ha
    have hc : (edgeSlots M.faceEdge a).card = 2 := by rw [M.slotCount, if_neg ha]
    obtain ⟨p, q, hpq, he⟩ := Finset.card_eq_two.mp hc
    have hp : p ∈ edgeSlots M.faceEdge a := by simp [he]
    have hq : q ∈ edgeSlots M.faceEdge a := by simp [he]
    have hne : p ∉ ({q} : Finset (Fin f × Fin 3)) := by simpa only [Finset.mem_singleton] using hpq
    rw [he, Finset.sum_insert hne, Finset.sum_singleton]
    exact hpaired a ha p q hp hq hpq

end Bolza.TorusSideHandleSlotOrientation
