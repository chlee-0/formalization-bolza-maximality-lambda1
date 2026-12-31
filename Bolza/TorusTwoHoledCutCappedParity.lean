/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBase
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutCappedParity

open PaperSkeleton.BersDraft.CutMeshBase

/-- Count the orbits of a finite permutation, including its singleton
orbits. A cap may contribute a singleton face orbit. -/
def orbitCount {D : Type*} [Fintype D] [DecidableEq D] (p : Equiv.Perm D) : ℕ :=
  p.cycleType.card + Fintype.card (Function.fixedPoints p)

private theorem sign_eq_pow {D : Type*} [Fintype D] [DecidableEq D] (p : Equiv.Perm D) :
    Equiv.Perm.sign p = (-1 : ℤˣ) ^ (Fintype.card D + orbitCount p) := by
  have h := Equiv.Perm.card_fixedPoints p
  have hsum := Equiv.Perm.sum_cycleType_le p
  rw [Equiv.Perm.sign_of_cycleType]
  have he : Fintype.card D + orbitCount p =
      (p.cycleType.sum + p.cycleType.card) + 2 * Fintype.card (Function.fixedPoints p) := by
    unfold orbitCount
    omega
  rw [he, pow_add (-1 : ℤˣ) (p.cycleType.sum + p.cycleType.card)
    (2 * Fintype.card (Function.fixedPoints p)),
    pow_mul (-1 : ℤˣ) 2 (Fintype.card (Function.fixedPoints p))]
  simp only [neg_one_sq, one_pow, mul_one]

/-- Each edge has two darts, one for each direction. Capping a boundary
cycle uses its second darts and leaves the vertex and edge labels intact. -/
def edgeReversal (e : ℕ) : Equiv.Perm (Fin e × Bool) where
  toFun p := (p.1, !p.2)
  invFun p := (p.1, !p.2)
  left_inv := by rintro ⟨a, b⟩; cases b <;> rfl
  right_inv := by rintro ⟨a, b⟩; cases b <;> rfl

private theorem edgeReversal_sign (e : ℕ) :
    Equiv.Perm.sign (edgeReversal e) = (-1 : ℤˣ) ^ e := by
  have hsq : edgeReversal e ^ 2 = 1 := by
    apply Equiv.ext
    rintro ⟨a, b⟩
    rw [pow_two, Equiv.Perm.mul_apply]
    cases b <;> rfl
  letI edgeReversalNoFixed : IsEmpty (Function.fixedPoints (edgeReversal e)) := by
    refine ⟨?_⟩
    rintro ⟨⟨a, b⟩, hb⟩
    change edgeReversal e (a, b) = (a, b) at hb
    have hs : (!b) = b := congrArg Prod.snd hb
    cases b <;> cases hs
  have hfixed : Fintype.card (Function.fixedPoints (edgeReversal e)) = 0 :=
    Fintype.card_of_isEmpty
  have hd : Fintype.card (Fin e × Bool) = e * 2 := by simp
  rw [Equiv.Perm.sign_of_pow_two_eq_one hsq, hfixed, hd, Nat.sub_zero,
    Nat.mul_div_cancel _ (by norm_num : 0 < (2 : ℕ))]

/-- The two appearances of each edge are triangle sides or sides of
the disks that cap the original labelled boundary cycles. -/
abbrev CappedSlots {v e f b : ℕ} (M : SurfaceMesh v e f b) :=
  (Fin f × Fin 3) ⊕ (Σ i : Fin b, Fin ((M.cycle i).length + 1))

/-- The oriented rotation on the given mesh, including the disks
that cap its boundary. The orbit counts include singleton stars and caps. -/
structure CappedRotation {v e f b : ℕ} (M : SurfaceMesh v e f b) where
  slot : (Fin e × Bool) ≃ CappedSlots M
  slotEdge : ∀ p, p.1 = match slot p with
    | Sum.inl q => M.faceEdge q.1 q.2
    | Sum.inr q => (M.cycle q.1).edge q.2
  facePositive : Fin f → Bool
  capPositive : Fin b → Bool
  faceNext : Equiv.Perm (Fin e × Bool)
  nextSlot : ∀ p, slot (faceNext p) = match slot p with
    | Sum.inl ⟨q, i⟩ => Sum.inl (q, if facePositive q then i + 1 else i - 1)
    | Sum.inr ⟨q, i⟩ => Sum.inr ⟨q, if capPositive q then i + 1 else i - 1⟩
  tail : Fin e × Bool → Fin v
  tailSlot : ∀ p, tail p = match slot p with
    | Sum.inl ⟨q, i⟩ => M.corner q (if facePositive q then i else i + 1)
    | Sum.inr ⟨q, i⟩ => (M.cycle q).vertex (if capPositive q then i else i + 1)
  reverseHead : ∀ p, tail (edgeReversal e p) = tail (faceNext p)
  vertexLink : ∀ p q, (faceNext * edgeReversal e).SameCycle p q ↔ tail p = tail q
  faceOrbits : orbitCount faceNext = f + b
  vertexOrbits : orbitCount (faceNext * edgeReversal e) = v

private theorem even_of_sign_identity (v e F : ℕ)
    (h : (-1 : ℤ) ^ v = (-1 : ℤ) ^ F * (-1 : ℤ) ^ e) :
    Even ((v : ℤ) - e + F) := by
  have hpow : (-1 : ℤ) ^ (v + (F + e)) = 1 := by
    rw [pow_add (-1 : ℤ) v (F + e), pow_add (-1 : ℤ) F e, ← h,
      ← pow_add (-1 : ℤ) v v, ← two_mul, pow_mul (-1 : ℤ) 2 v]
    simp only [neg_one_sq, one_pow]
  obtain ⟨k, hk⟩ :=
    (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℤ) ≠ 1)).mp hpow
  have hk' : (v : ℤ) + ((F : ℤ) + (e : ℤ)) = (k : ℤ) + (k : ℤ) := by
    exact_mod_cast hk
  exact ⟨(k : ℤ) - e, by omega⟩

/-- The sign identity for face successor, edge reversal and vertex
successor gives even Euler characteristic after capping. -/
theorem cappedEuler_even {v e f b : ℕ} {M : SurfaceMesh v e f b} (R : CappedRotation M) :
    Even ((v : ℤ) - e + f + b) := by
  have h := map_mul Equiv.Perm.sign R.faceNext (edgeReversal e)
  rw [sign_eq_pow (R.faceNext * edgeReversal e), sign_eq_pow R.faceNext,
    edgeReversal_sign, R.vertexOrbits, R.faceOrbits] at h
  have hd : Fintype.card (Fin e × Bool) = e * 2 := by simp
  have heven : Even (Fintype.card (Fin e × Bool)) := ⟨e, by omega⟩
  simp only [pow_add (-1 : ℤˣ) (Fintype.card (Fin e × Bool)),
    heven.neg_one_pow, one_mul] at h
  have hi := congrArg (fun u : ℤˣ => (u : ℤ)) h
  have hs : (-1 : ℤ) ^ v = (-1 : ℤ) ^ (f + b) * (-1 : ℤ) ^ e := by
    simpa using hi
  simpa only [Nat.cast_add, add_assoc] using even_of_sign_identity v e (f + b) hs

end Bolza.TorusTwoHoledCutCappedParity
