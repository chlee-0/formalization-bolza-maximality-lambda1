/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshDualTree
import Mathlib.Algebra.BigOperators.Ring.Finset
import Lean.Elab.Tactic.Omega

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleSignedSlots

open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshDualTree
open scoped BigOperators

variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

/-- The direction of each face slot relative to its labelled edge. An
interior edge has opposite directions on its two occurrences. -/
structure SlotOrientation (M : SurfaceMesh v e f b) where
  sign : Fin f × Fin 3 → ℤ
  sign_sq : ∀ p, sign p ^ 2 = 1
  interior_balance : ∀ a ∉ M.boundaryEdges, (∑ p ∈ edgeSlots M.faceEdge a, sign p) = 0

/-- The oriented sum of integer edge weights around one triangular face. -/
def faceSum (O : SlotOrientation M) (w : Fin e → ℤ) (q : Fin f) : ℤ :=
  ∑ i : Fin 3, O.sign (q, i) * w (M.faceEdge q i)

/-- Interior slots cancel in the sum over all faces when the weights vanish
on the boundary labels. -/
theorem faceSum_total_eq_zero (O : SlotOrientation M) (w : Fin e → ℤ)
    (hw : ∀ a ∈ M.boundaryEdges, w a = 0) : (∑ q : Fin f, faceSum O w q) = 0 := by
  let label (p : Fin f × Fin 3) := M.faceEdge p.1 p.2
  let weight (p : Fin f × Fin 3) := O.sign p * w (label p)
  have hsum : (∑ a : Fin e, ∑ p ∈ edgeSlots M.faceEdge a, weight p) = ∑ p, weight p :=
    Finset.sum_fiberwise_of_maps_to (g := label) (fun p _ => Finset.mem_univ (label p)) weight
  rw [Fintype.sum_prod_type] at hsum
  change (∑ q : Fin f, ∑ i : Fin 3, weight (q, i)) = 0
  rw [← hsum]
  apply Finset.sum_eq_zero
  intro a _
  have hterm (p : Fin f × Fin 3) (hp : p ∈ edgeSlots M.faceEdge a) : weight p = O.sign p * w a :=
    congrArg (fun l => O.sign p * w l) ((mem_edgeSlots _ _ _).mp hp)
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  by_cases ha : a ∈ M.boundaryEdges
  · rw [hw a ha, mul_zero]
  · rw [O.interior_balance a ha, zero_mul]

theorem faceSum_add (O : SlotOrientation M) (w u : Fin e → ℤ) (q : Fin f) :
    faceSum O (fun a => w a + u a) q = faceSum O w q + faceSum O u q := by
  simp only [faceSum, mul_add, Finset.sum_add_distrib]

/-- A correction supported on just one edge label. -/
def singleWeight (a : Fin e) (k : ℤ) (d : Fin e) : ℤ := if d = a then k else 0

private theorem single_face_filter (O : SlotOrientation M) (a : Fin e) (k : ℤ) (r : Fin f) :
    faceSum O (singleWeight a k) r =
      ∑ l ∈ Finset.univ.filter (fun l => M.faceEdge r l = a), O.sign (r, l) * k := by
  rw [Finset.sum_filter]
  simp only [faceSum, singleWeight, mul_ite, mul_zero]

/-- An attached dual-tree label changes exactly the two incident face sums. -/
theorem faceSum_single_of_two_slots (O : SlotOrientation M) {a : Fin e}
    {p q : Fin f} {i j : Fin 3} (hpq : p ≠ q)
    (hslots : edgeSlots M.faceEdge a = {(p, i), (q, j)}) (k : ℤ) (r : Fin f) :
    faceSum O (singleWeight a k) r =
      if r = p then O.sign (p, i) * k else if r = q then O.sign (q, j) * k else 0 := by
  have hmem (u : Fin f) (l : Fin 3) : M.faceEdge u l = a ↔
      (u = p ∧ l = i) ∨ (u = q ∧ l = j) := by
    rw [← mem_edgeSlots M.faceEdge a (u, l), hslots]
    simp
  rw [single_face_filter]
  by_cases hrp : r = p
  · subst r
    have he : (Finset.univ.filter fun l => M.faceEdge p l = a) = {i} := by
      ext l
      simp [hmem, hpq]
    rw [if_pos rfl, he, Finset.sum_singleton]
  by_cases hrq : r = q
  · subst r
    have he : (Finset.univ.filter fun l => M.faceEdge q l = a) = {j} := by
      ext l
      simp [hmem, hpq.symm]
    rw [if_neg hpq.symm, if_pos rfl, he, Finset.sum_singleton]
  · have he : (Finset.univ.filter fun l => M.faceEdge r l = a) = ∅ := by
      ext l
      simp [hmem, hrp, hrq]
    rw [if_neg hrp, if_neg hrq, he, Finset.sum_empty]

/-- The two slots of an interior label have opposite directions. -/
theorem opposite_of_two_slots (O : SlotOrientation M) {a : Fin e} {p q : Fin f} {i j : Fin 3}
    (hpq : p ≠ q) (ha : a ∉ M.boundaryEdges)
    (hslots : edgeSlots M.faceEdge a = {(p, i), (q, j)}) : O.sign (p, i) = -O.sign (q, j) := by
  have h := O.interior_balance a ha
  have hne : (p, i) ∉ ({(q, j)} : Finset (Fin f × Fin 3)) := by simp [hpq]
  rw [hslots, Finset.sum_insert hne, Finset.sum_singleton] at h
  omega

end Bolza.TorusSideHandleSignedSlots
