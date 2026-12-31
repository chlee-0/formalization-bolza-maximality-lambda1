/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBase
import Lean.Elab.Tactic.Omega

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshDualTree

open CutMeshBase

variable {v e f b : ℕ}

/-- A tree grown by attaching a fresh face along a shared edge. Recording
the two slots selects a specific primal label even for parallel dual edges. -/
inductive DualTree (M : SurfaceMesh v e f b) : Finset (Fin f) → Finset (Fin e) → Prop
  | root (p : Fin f) : DualTree M {p} ∅
  | attach {faces : Finset (Fin f)} {removed : Finset (Fin e)}
      {p q : Fin f} (i j : Fin 3) (T : DualTree M faces removed)
      (hp : p ∈ faces) (hq : q ∉ faces) (he : M.faceEdge p i = M.faceEdge q j)
      (ha : M.faceEdge p i ∉ removed) :
      DualTree M (insert q faces) (insert (M.faceEdge p i) removed)

variable {M : SurfaceMesh v e f b}

theorem slots_of_shared_edge {p q : Fin f} {i j : Fin 3}
    (hpq : p ≠ q) (he : M.faceEdge p i = M.faceEdge q j) :
    edgeSlots M.faceEdge (M.faceEdge p i) = {(p, i), (q, j)} := by
  have hd : (p, i) ≠ (q, j) := fun h => hpq (congrArg Prod.fst h)
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact (mem_edgeSlots _ _ _).mpr rfl
    · obtain rfl := Finset.mem_singleton.mp ha
      exact (mem_edgeSlots _ _ _).mpr he.symm
  · rw [M.slotCount]
    split <;> simp [hd]

theorem DualTree.slot_mem_faces {faces : Finset (Fin f)} {removed : Finset (Fin e)}
    (T : DualTree M faces removed) :
    ∀ a ∈ removed, ∀ s ∈ edgeSlots M.faceEdge a, s.1 ∈ faces := by
  induction T with
  | root => simp
  | @attach faces removed p q i j T hp hq he ha ih =>
    intro a hremoved s hs
    rcases Finset.mem_insert.mp hremoved with rfl | hremoved
    · have hpq : p ≠ q := fun h => hq (h ▸ hp)
      rw [slots_of_shared_edge hpq he] at hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact Finset.mem_insert_of_mem hp
      · obtain rfl := Finset.mem_singleton.mp hs
        exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (ih a hremoved s hs)

theorem DualTree.card_faces {faces : Finset (Fin f)} {removed : Finset (Fin e)}
    (T : DualTree M faces removed) : removed.card + 1 = faces.card := by
  induction T with
  | root => simp
  | attach _ _ _ _ hq _ ha ih =>
    rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hq, ← ih]

theorem DualTree.not_boundary {faces : Finset (Fin f)} {removed : Finset (Fin e)}
    (T : DualTree M faces removed) : ∀ a ∈ removed, a ∉ M.boundaryEdges := by
  induction T with
  | root => simp
  | @attach faces removed p q i j T hp hq he ha ih =>
    intro a hremoved
    rcases Finset.mem_insert.mp hremoved with rfl | hremoved
    · have hpq : p ≠ q := fun h => hq (h ▸ hp)
      have hd : (p, i) ≠ (q, j) := fun h => hpq (congrArg Prod.fst h)
      intro hb
      have hc := M.slotCount (M.faceEdge p i)
      rw [if_pos hb, slots_of_shared_edge hpq he] at hc
      simp [hd] at hc
    · exact ih a hremoved

private theorem exists_leaving {G : SimpleGraph (Fin f)} {seen : Finset (Fin f)}
    {p q : Fin f} (hp : p ∈ seen) (hq : q ∉ seen) (h : G.Reachable p q) :
    ∃ x ∈ seen, ∃ y ∉ seen, G.Adj x y := by
  classical
  by_contra hcross
  have step {x y : Fin f} (hxy : G.Adj x y) (hx : x ∈ seen) : y ∈ seen := by
    by_contra hy
    exact hcross ⟨x, hx, y, hy, hxy⟩
  have closed {y : Fin f} (w : Relation.ReflTransGen G.Adj p y) : y ∈ seen := by
    induction w with
    | refl => exact hp
    | tail _ hxy ih => exact step hxy ih
  exact hq (closed ((SimpleGraph.reachable_iff_reflTransGen p q).mp h))

private theorem extend_to_all (n : ℕ) :
    ∀ {faces : Finset (Fin f)} {removed : Finset (Fin e)},
      DualTree M faces removed → faces.Nonempty → f - faces.card = n →
        ∃ allRemoved, DualTree M Finset.univ allRemoved := by
  classical
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro faces removed T hn hncard
    by_cases hall : faces = Finset.univ
    · subst faces
      exact ⟨removed, T⟩
    have hmissing : ∃ q : Fin f, q ∉ faces := by
      by_contra h
      apply hall (Finset.eq_univ_of_forall ?_)
      intro q
      by_contra hq
      exact h ⟨q, hq⟩
    obtain ⟨q, hq⟩ := hmissing
    obtain ⟨p, hp⟩ := hn
    obtain ⟨x, hx, y, hy, hxy⟩ := exists_leaving hp hq (M.dualConnected.preconnected p q)
    change x ≠ y ∧ ∃ i j, M.faceEdge x i = M.faceEdge y j at hxy
    obtain ⟨_, i, j, he⟩ := hxy
    have hnew : M.faceEdge x i ∉ removed := by
      intro ha
      exact hy (T.slot_mem_faces _ ha (y, j) ((mem_edgeSlots _ _ _).mpr he.symm))
    have hlt : f - (insert y faces).card < n := by
      have hle : (insert y faces).card ≤ f := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          Finset.card_le_card (Finset.subset_univ (insert y faces))
      rw [Finset.card_insert_of_notMem hy] at hle ⊢
      omega
    exact ih _ hlt (DualTree.attach i j T hx hy he hnew) ⟨x, Finset.mem_insert_of_mem hx⟩ rfl

theorem exists_dualTree (M : SurfaceMesh v e f b) :
    ∃ removed, DualTree M Finset.univ removed := by
  obtain ⟨p⟩ := M.dualConnected.nonempty
  exact extend_to_all _ (DualTree.root p) ⟨p, Finset.mem_singleton_self p⟩ rfl

end Bolza.PaperSkeleton.BersDraft.CutMeshDualTree
