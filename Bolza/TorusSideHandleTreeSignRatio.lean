/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleTreeSigns
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleTreeSignRatio

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open TorusSideHandleFaceRamps TorusSideHandleSlotOrientation TorusSideHandleTreeSigns

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private theorem slot_product (R : CellRealization K M) (s t : Fin f → ℤ) (p : Fin f × Fin 3) :
    faceSlotSign R s p * faceSlotSign R t p = s p.1 * t p.1 := by
  let d := attachingDirection (R.edgeParameter p.1 p.2)
  change (s p.1 * d) * (t p.1 * d) = s p.1 * t p.1
  have hd : d ^ 2 = 1 := attachingDirection_sq _
  rw [mul_mul_mul_comm, ← pow_two, hd, mul_one]

private theorem face_product_eq_of_cancel (R : CellRealization K M) (s t : Fin f → ℤ)
    (p q : Fin f × Fin 3) (hs : faceSlotSign R s p + faceSlotSign R s q = 0)
    (ht : faceSlotSign R t p + faceSlotSign R t q = 0) : s p.1 * t p.1 = s q.1 * t q.1 := by
  have hs' : faceSlotSign R s p = -faceSlotSign R s q := by omega
  have ht' : faceSlotSign R t p = -faceSlotSign R t q := by omega
  rw [← slot_product R s t p, ← slot_product R s t q, hs', ht', neg_mul_neg]

/-- Any two sign choices cancelling on a dual tree differ by one
factor on the faces of the tree. -/
theorem face_product_constant (R : CellRealization K M) {faces : Finset (Fin f)} {edges : Finset (Fin e)}
    (T : DualTree M faces edges) (s t : Fin f → ℤ)
    (hs : ∀ a ∈ edges, CancelsAt R s a) (ht : ∀ a ∈ edges, CancelsAt R t a) :
    ∃ c : ℤ, ∀ p ∈ faces, s p * t p = c := by
  revert hs ht
  induction T with
  | root p =>
    intro _ _
    refine ⟨s p * t p, fun q hq => ?_⟩
    obtain rfl := Finset.mem_singleton.mp hq
    rfl
  | @attach faces edges p q i j T hp hq he ha ih =>
    intro hs ht
    obtain ⟨c, hc⟩ := ih (fun a hm => hs a (Finset.mem_insert_of_mem hm))
      (fun a hm => ht a (Finset.mem_insert_of_mem hm))
    refine ⟨c, fun r hr => ?_⟩
    rcases Finset.mem_insert.mp hr with hrq | hr
    · let a := M.faceEdge p i
      have hm : a ∈ insert a edges := Finset.mem_insert_self _ _
      have h₀ : (p, i) ∈ edgeSlots M.faceEdge a := (mem_edgeSlots _ _ _).mpr rfl
      have h₁ : (q, j) ∈ edgeSlots M.faceEdge a := (mem_edgeSlots _ _ _).mpr he.symm
      have hne : (p, i) ≠ (q, j) := by
        intro h
        have hpq : p = q := congrArg Prod.fst h
        exact hq (hpq ▸ hp)
      have heq := face_product_eq_of_cancel R s t (p, i) (q, j)
        (hs a hm _ _ h₀ h₁ hne) (ht a hm _ _ h₀ h₁ hne)
      rw [hrq]
      exact heq.symm.trans (hc p hp)
    · exact hc r hr

/-- A second choice cancelling on a spanning tree may be used to check
any remaining edge for the fixed `treeSigns`. -/
theorem cancelsAt_treeSigns_of_compatible (R : CellRealization K M) {edges : Finset (Fin e)}
    (T : DualTree M Finset.univ edges) (s : Fin f → ℤ) (hsq : ∀ p, s p ^ 2 = 1)
    (hs : ∀ a ∈ edges, CancelsAt R s a) (a : Fin e) (ha : CancelsAt R s a) :
    CancelsAt R (treeSigns R T) a := by
  have ht := (exists_tree_signs R T).choose_spec.2
  obtain ⟨c, hc⟩ := face_product_constant R T (treeSigns R T) s ht hs
  have he (p : Fin f) : treeSigns R T p = c * s p := by
    rw [← hc p (Finset.mem_univ p), mul_assoc, ← pow_two, hsq, mul_one]
  intro p q hp hq hpq
  change treeSigns R T p.1 * attachingDirection (R.edgeParameter p.1 p.2) +
    treeSigns R T q.1 * attachingDirection (R.edgeParameter q.1 q.2) = 0
  simp only [he, mul_assoc, ← mul_add]
  exact (congrArg (fun z : ℤ => c * z) (ha p q hp hq hpq)).trans (mul_zero c)

end Bolza.TorusSideHandleTreeSignRatio
