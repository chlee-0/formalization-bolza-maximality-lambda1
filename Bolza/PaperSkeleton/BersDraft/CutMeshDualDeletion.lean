/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshDualTree
public import Bolza.PaperSkeleton.BersDraft.CutMeshPrimal
import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshDualDeletion

open CutMeshBase CutMeshPrimal CutMeshDualTree

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

/-- The other two slots of a triangle give a walk between the endpoints
of the selected slot. The corner labels may coincide. -/
private theorem triangle_detour {kept : Finset (Fin e)} (q : Fin f) (j : Fin 3)
    (h : ∀ k : Fin 3, k ≠ j → M.faceEdge q k ∈ kept) :
    (primal M.ends kept).Reachable (M.corner q j) (M.corner q (j + 1)) := by
  have step (k : Fin 3) (hk : k ≠ j) :
      (primal M.ends kept).Reachable (M.corner q k) (M.corner q (k + 1)) :=
    reachable_of_label (h k hk) (M.faceJoins q k)
  fin_cases j
  · exact ((step 1 (by decide +kernel)).trans (step 2 (by decide +kernel))).symm
  · exact ((step 2 (by decide +kernel)).trans (step 0 (by decide +kernel))).symm
  · exact ((step 0 (by decide +kernel)).trans (step 1 (by decide +kernel))).symm

private theorem other_slots_retained {faces : Finset (Fin f)} {removed : Finset (Fin e)}
    (T : DualTree M faces removed) {p q : Fin f} {i j : Fin 3}
    (hp : p ∈ faces) (hq : q ∉ faces) (he : M.faceEdge p i = M.faceEdge q j)
    (k : Fin 3) (hk : k ≠ j) :
    M.faceEdge q k ∈ (Finset.univ \ insert (M.faceEdge p i) removed) := by
  apply Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
  intro hm
  rcases Finset.mem_insert.mp hm with hs | hs
  · have hpq : p ≠ q := fun h => hq (h ▸ hp)
    have hslot := (mem_edgeSlots M.faceEdge (M.faceEdge p i) (q, k)).mpr hs
    rw [slots_of_shared_edge hpq he] at hslot
    rcases Finset.mem_insert.mp hslot with hfirst | hlast
    · exact hpq (congrArg Prod.fst hfirst).symm
    · exact hk (congrArg Prod.snd (Finset.mem_singleton.mp hlast))
  · exact hq (T.slot_mem_faces _ hs (q, k) ((mem_edgeSlots _ _ _).mpr rfl))

/-- The complement of the dual-tree labels remains connected in the primal
graph. At each attachment use the new face to bypass the deleted edge. -/
theorem preconnected_after_dualTree {faces : Finset (Fin f)} {removed : Finset (Fin e)}
    (T : DualTree M faces removed) :
    (primal M.ends (Finset.univ \ removed)).Preconnected := by
  induction T with
  | root => simpa using M.primalConnected.preconnected
  | @attach faces removed p q i j T hp hq he ha ih =>
    apply preconnected_of_replacements ih
    intro a hkept x y hxy
    by_cases hs : a = M.faceEdge p i
    · have hd := triangle_detour q j (other_slots_retained T hp hq he)
      have hend := M.faceJoins q j
      rw [hs, he, hend] at hxy
      exact reachable_of_unordered hxy.symm hd
    · exact reachable_of_label
        (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hm =>
          (Finset.mem_insert.mp hm).elim hs (Finset.mem_sdiff.mp hkept).2⟩) hxy

end Bolza.PaperSkeleton.BersDraft.CutMeshDualDeletion
