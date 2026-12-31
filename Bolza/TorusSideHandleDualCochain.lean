/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleSignedSlots
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleDualCochain

open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshDualTree
open TorusSideHandleSignedSlots
open scoped BigOperators

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

private theorem transfer_faceSum (O : SlotOrientation M) {a : Fin e} {p q : Fin f}
    {i j : Fin 3} (hpq : p ≠ q) (ha : a ∉ M.boundaryEdges)
    (hs : edgeSlots M.faceEdge a = {(p, i), (q, j)}) (k : ℤ) (r : Fin f) :
    faceSum O (singleWeight a (O.sign (q, j) * k)) r =
      if r = p then -k else if r = q then k else 0 := by
  have hq : O.sign (q, j) * (O.sign (q, j) * k) = k := by
    rw [← mul_assoc, ← pow_two, O.sign_sq, one_mul]
  have hp : O.sign (p, i) * (O.sign (q, j) * k) = -k := by
    rw [opposite_of_two_slots O hpq ha hs, neg_mul, hq]
  rw [faceSum_single_of_two_slots O hpq hs, hp, hq]

/-- A demand of total zero on a dual tree is realized by corrections on
its labels. Attaching a leaf transfers its demand through the new edge. -/
theorem exists_dual_correction (O : SlotOrientation M) {faces : Finset (Fin f)}
    {removed : Finset (Fin e)} (T : DualTree M faces removed) :
    ∀ d : Fin f → ℤ, (∑ q ∈ faces, d q) = 0 →
      ∃ w : Fin e → ℤ, (∀ a ∉ removed, w a = 0) ∧ ∀ q ∈ faces, faceSum O w q = d q := by
  induction T with
  | root p =>
    intro d hd
    have hp : d p = 0 := by simpa using hd
    refine ⟨fun _ => 0, fun _ _ => rfl, ?_⟩
    intro q hq
    obtain rfl := Finset.mem_singleton.mp hq
    simp [faceSum, hp]
  | @attach faces removed p q i j T hp hq he ha ih =>
    intro d hd
    let a := M.faceEdge p i
    have hpq : p ≠ q := fun h => hq (h ▸ hp)
    have haInterior : a ∉ M.boundaryEdges :=
      (DualTree.attach i j T hp hq he ha).not_boundary a (Finset.mem_insert_self _ _)
    have hs : edgeSlots M.faceEdge a = {(p, i), (q, j)} := slots_of_shared_edge hpq he
    let d' (r : Fin f) := d r + if r = p then d q else 0
    have htotal : (∑ r ∈ faces, d' r) = 0 := by
      have hadd : (∑ r ∈ faces, if r = p then d q else 0) = d q :=
        Finset.sum_ite_eq_of_mem' faces p (fun _ => d q) hp
      simp only [d', Finset.sum_add_distrib, hadd]
      rw [Finset.sum_insert hq] at hd
      omega
    obtain ⟨w, hw, hface⟩ := ih d' htotal
    let u := singleWeight a (O.sign (q, j) * d q)
    have htransfer (r : Fin f) : faceSum O u r =
        if r = p then -d q else if r = q then d q else 0 :=
      transfer_faceSum O hpq haInterior hs (d q) r
    have hfaceq : faceSum O w q = 0 := by
      unfold faceSum
      apply Finset.sum_eq_zero
      intro l _
      have hnew : M.faceEdge q l ∉ removed := fun hm =>
        hq (T.slot_mem_faces _ hm (q, l) ((mem_edgeSlots _ _ _).mpr rfl))
      rw [hw _ hnew, mul_zero]
    refine ⟨fun l => w l + u l, ?_, ?_⟩
    · intro l hl
      have h : l ∉ removed := fun hm => hl (Finset.mem_insert_of_mem hm)
      have hne : l ≠ a := fun heq => hl (Finset.mem_insert.mpr (Or.inl heq))
      simp only [hw l h, u, singleWeight, if_neg hne, zero_add]
    · intro r hr
      rw [faceSum_add, htransfer]
      rcases Finset.mem_insert.mp hr with rfl | hr
      · rw [hfaceq, if_neg hpq.symm, if_pos rfl, zero_add]
      · have hrq : r ≠ q := fun h => hq (h ▸ hr)
        rw [hface r hr, if_neg hrq]
        by_cases hrp : r = p
        · rw [if_pos hrp]
          simp [d', hrp]
        · rw [if_neg hrp]
          simp [d', hrp]

/-- A weight equal to zero on boundary labels extends to a face cocycle
by changing only labels of the dual spanning tree. -/
theorem exists_closed_weight (O : SlotOrientation M) {removed : Finset (Fin e)}
    (T : DualTree M Finset.univ removed) (seed : Fin e → ℤ)
    (hseed : ∀ a ∈ M.boundaryEdges, seed a = 0) :
    ∃ w : Fin e → ℤ, (∀ a ∉ removed, w a = seed a) ∧ ∀ q, faceSum O w q = 0 := by
  have hsum : (∑ q : Fin f, -faceSum O seed q) = 0 := by
    rw [Finset.sum_neg_distrib, faceSum_total_eq_zero O seed hseed, neg_zero]
  obtain ⟨u, hu, hp⟩ := exists_dual_correction O T (fun q => -faceSum O seed q) hsum
  refine ⟨fun a => seed a + u a, ?_, ?_⟩
  · intro a ha
    change seed a + u a = seed a
    rw [hu a ha, add_zero]
  · intro q
    rw [faceSum_add, hp q (Finset.mem_univ q), add_neg_cancel]

end Bolza.TorusSideHandleDualCochain
