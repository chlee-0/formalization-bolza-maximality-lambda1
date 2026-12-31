/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshDualTree

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsAttachSlots

open CutMeshBase CutMeshDualTree

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}
variable {faces : Finset (Fin f)} {removed : Finset (Fin e)}
variable {p q : Fin f} {i j : Fin 3}

/-- The fresh triangle has one side on the tree seam and no side on
any of the previous seams. -/
theorem new_slot_sewn_iff (D : DualTree M faces removed)
    (hp : p ∈ faces) (hq : q ∉ faces) (he : M.faceEdge p i = M.faceEdge q j)
    (l : Fin 3) : M.faceEdge q l ∈ insert (M.faceEdge p i) removed ↔ l = j := by
  have hpq : p ≠ q := fun h => hq (h ▸ hp)
  constructor
  · intro hl
    rcases Finset.mem_insert.mp hl with ha | ha
    · have hs := (mem_edgeSlots M.faceEdge (M.faceEdge p i) (q, l)).mpr ha
      rw [slots_of_shared_edge (M := M) (i := i) (j := j) hpq he] at hs
      rcases Finset.mem_insert.mp hs with hpl | hqj
      · have hqp : q = p := congrArg Prod.fst hpl
        exact (hq (hqp.symm ▸ hp)).elim
      · exact congrArg Prod.snd (Finset.mem_singleton.mp hqj)
    · exact (hq (D.slot_mem_faces _ ha (q, l) ((mem_edgeSlots _ _ _).mpr rfl))).elim
  · rintro rfl
    exact Finset.mem_insert.mpr (Or.inl he.symm)

/-- Among old triangle slots the joining edge occurs at the chosen arc.
Its other occurrence belongs to the fresh triangle. -/
theorem old_joining_slot_iff (hp : p ∈ faces) (hq : q ∉ faces)
    (he : M.faceEdge p i = M.faceEdge q j) {r : Fin f} (hr : r ∈ faces) (l : Fin 3) :
    M.faceEdge r l = M.faceEdge p i ↔ (r, l) = (p, i) := by
  have hpq : p ≠ q := fun h => hq (h ▸ hp)
  constructor
  · intro h
    have hs := (mem_edgeSlots M.faceEdge (M.faceEdge p i) (r, l)).mpr h
    rw [slots_of_shared_edge (M := M) (i := i) (j := j) hpq he] at hs
    rcases Finset.mem_insert.mp hs with hm | hm
    · exact hm
    · have hrq : r = q := congrArg Prod.fst (Finset.mem_singleton.mp hm)
      exact (hq (hrq ▸ hr)).elim
  · intro h
    exact congrArg (fun s : Fin f × Fin 3 => M.faceEdge s.1 s.2) h

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsAttachSlots
