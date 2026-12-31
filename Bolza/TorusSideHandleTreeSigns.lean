/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleSlotOrientation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleTreeSigns

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open TorusSideHandleFaceRamps TorusSideHandleSlotOrientation

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

/-- The two distinct slots of a label induce opposite signed directions. -/
def CancelsAt (R : CellRealization K M) (sense : Fin f → ℤ) (a : Fin e) : Prop :=
  ∀ p q : Fin f × Fin 3, p ∈ edgeSlots M.faceEdge a → q ∈ edgeSlots M.faceEdge a → p ≠ q →
    faceSlotSign R sense p + faceSlotSign R sense q = 0

private theorem cancelsAt_of_slot_pair (R : CellRealization K M) (sense : Fin f → ℤ) (a : Fin e)
    (p q : Fin f × Fin 3) (hslots : edgeSlots M.faceEdge a = {p, q})
    (hpair : faceSlotSign R sense p + faceSlotSign R sense q = 0) : CancelsAt R sense a := by
  intro s t hs ht hst
  rw [hslots] at hs ht
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs ht
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact (hst rfl).elim
  · exact hpair
  · rw [add_comm]
    exact hpair
  · exact (hst rfl).elim

/-- Each new face can be oriented to cancel the already oriented face
at the attaching edge of the dual tree. -/
theorem exists_tree_signs (R : CellRealization K M) {faces : Finset (Fin f)} {edges : Finset (Fin e)}
    (T : DualTree M faces edges) :
    ∃ sense : Fin f → ℤ, (∀ q, sense q ^ 2 = 1) ∧ ∀ a ∈ edges, CancelsAt R sense a := by
  classical
  induction T with
  | root p =>
    refine ⟨fun _ => 1, fun _ => one_pow _, ?_⟩
    intro a ha
    exact (Finset.notMem_empty a ha).elim
  | @attach faces edges p q i j T hp hq he ha ih =>
    obtain ⟨sense, hsense, hcancel⟩ := ih
    let d := attachingDirection (R.edgeParameter q j)
    let t := faceSlotSign R sense (p, i)
    let sense' (u : Fin f) : ℤ := if u = q then -(t * d) else sense u
    have hkeep (u : Fin f) (hu : u ∈ faces) : sense' u = sense u := by
      have hne : u ≠ q := fun h => hq (h ▸ hu)
      exact if_neg hne
    have hnew : sense' q = -(t * d) := if_pos rfl
    have hd : d ^ 2 = 1 := attachingDirection_sq _
    have ht : t ^ 2 = 1 := by
      change (sense p * attachingDirection (R.edgeParameter p i)) ^ 2 = 1
      rw [mul_pow, hsense, attachingDirection_sq, one_mul]
    have hpair : faceSlotSign R sense' (p, i) + faceSlotSign R sense' (q, j) = 0 := by
      change sense' p * attachingDirection (R.edgeParameter p i) + sense' q * d = 0
      rw [hkeep p hp, hnew]
      change t + -(t * d) * d = 0
      rw [neg_mul, mul_assoc, ← pow_two, hd, mul_one, add_neg_cancel]
    refine ⟨sense', ?_, ?_⟩
    · intro u
      by_cases hu : u = q
      · subst u
        rw [hnew, neg_sq, mul_pow, ht, hd, one_mul]
      · exact (congrArg (fun s : ℤ => s ^ 2) (if_neg hu : sense' u = sense u)).trans (hsense u)
    · intro a hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · have hpq : p ≠ q := fun h => hq (h ▸ hp)
        exact cancelsAt_of_slot_pair R sense' _ _ _ (slots_of_shared_edge hpq he) hpair
      · intro s u hs hu hne
        change sense' s.1 * attachingDirection (R.edgeParameter s.1 s.2) +
          sense' u.1 * attachingDirection (R.edgeParameter u.1 u.2) = 0
        rw [hkeep _ (T.slot_mem_faces a hm s hs), hkeep _ (T.slot_mem_faces a hm u hu)]
        exact hcancel a hm s u hs hu hne

/-- Fix a choice of face signs that cancel along the supplied tree. -/
def treeSigns (R : CellRealization K M) {edges : Finset (Fin e)}
    (T : DualTree M Finset.univ edges) : Fin f → ℤ := (exists_tree_signs R T).choose

/-- For the fixed signs it suffices to check the interior labels outside
the tree. All labels used to attach new faces already cancel. -/
theorem treeSigns_cancel_of_off_tree (R : CellRealization K M) {edges : Finset (Fin e)}
    (T : DualTree M Finset.univ edges)
    (hoff : ∀ a ∉ M.boundaryEdges, a ∉ edges → CancelsAt R (treeSigns R T) a) :
    (∀ q, (treeSigns R T q) ^ 2 = 1) ∧ ∀ a ∉ M.boundaryEdges, CancelsAt R (treeSigns R T) a := by
  have ht := (exists_tree_signs R T).choose_spec
  refine ⟨ht.1, fun a ha => ?_⟩
  by_cases hm : a ∈ edges
  · exact ht.2 a hm
  · exact hoff a ha hm

end Bolza.TorusSideHandleTreeSigns
