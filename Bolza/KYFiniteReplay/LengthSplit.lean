/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYFiniteReplay.Basic
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.LengthSplit

open Bolza.PaperSkeleton.RationalBoxes
open Bolza.KYFiniteReplay.Basic

def child (Q : Cell) (b : Bits) : Cell :=
  { Q with lengths :=
      ⟨Q.lengths.origin, Q.lengths.width / 2,
       fun i => 2 * Q.lengths.index i + if b.bit i then 1 else 0⟩ }

def children (Q : Cell) : List Cell := allBits.map (child Q)

private theorem child_endpoints (Q : Cell) (b : Bits) (i : Fin 3) :
    ((child Q b).lengths.lo i, (child Q b).lengths.hi i) =
    if b.bit i then (Q.lengths.mid i, Q.lengths.hi i)
    else (Q.lengths.lo i, Q.lengths.mid i) := by
  cases h : b.bit i <;>
    simp [child, LengthCell.lo, LengthCell.hi, LengthCell.mid, h,
      Nat.cast_mul, Nat.cast_add] <;>
    first | (constructor <;> ring) | ring

private theorem ordered_child (Q : Cell) (x : Axis → ℝ) (b : Bits)
    (hQ : Monotone Q.lengths.index) (hx : Monotone (fun i => x (.inl i)))
    (hb : ∀ i, b.bit i = true ↔ (Q.lengths.mid i : ℝ) < x (.inl i)) :
    Monotone (child Q b).lengths.index := by
  intro i j hij
  have hidx := hQ hij
  by_cases he : Q.lengths.index i = Q.lengths.index j
  · have hm : Q.lengths.mid i = Q.lengths.mid j := by
      simp [LengthCell.mid, LengthCell.lo, he]
    have himp (hi : b.bit i = true) : b.bit j = true :=
      (hb j).mpr (by simpa only [hm] using ((hb i).mp hi).trans_le (hx hij))
    cases hi : b.bit i <;> cases hj : b.bit j
    all_goals simp only [child, hi, hj, Bool.false_eq_true, if_false, if_true]
    all_goals try omega
    have heq := himp hi
    rw [hj] at heq
    cases heq
  · cases hi : b.bit i <;> cases hj : b.bit j <;> simp [child, hi, hj] <;> omega

private theorem child_contains (Q : Cell) (x : Axis → ℝ) (b : Bits)
    (hx : Q.box.contains x)
    (hb : ∀ i, b.bit i = true ↔ (Q.lengths.mid i : ℝ) < x (.inl i)) :
    (child Q b).box.contains x := by
  intro axis
  cases axis with
  | inr i => exact hx (.inr i)
  | inl i =>
    have h := child_endpoints Q b i
    change (((child Q b).lengths.lo i : ℚ) : ℝ) ≤ x (.inl i) ∧
      x (.inl i) ≤ (((child Q b).lengths.hi i : ℚ) : ℝ)
    cases hi : b.bit i
    · simp [hi] at h
      rw [h.1, h.2]
      refine ⟨(hx (.inl i)).1, le_of_not_gt ?_⟩
      intro hmid
      have he := (hb i).mpr hmid
      rw [hi] at he
      cases he
    · simp [hi] at h
      rw [h.1, h.2]
      exact ⟨((hb i).mp hi).le, (hx (.inl i)).2⟩

/-- Assign a midpoint to its low child on every axis. Equal parent indices
have equal midpoints. This choice keeps the child indices ordered even if
the point is on several shared faces. -/
theorem covers (Q : Cell) (x : Axis → ℝ) (hQ : Q.active x)
    (hx : Monotone (fun i => x (.inl i))) :
    ∃ R ∈ children Q, R.active x := by
  classical
  let b := Bits.ofFn (fun i => decide ((Q.lengths.mid i : ℝ) < x (.inl i)))
  have hb (i : Fin 3) : b.bit i = true ↔ (Q.lengths.mid i : ℝ) < x (.inl i) := by
    simp [b, Bits.ofFn_at]
  exact ⟨child Q b, List.mem_map.mpr ⟨b, mem_allBits b, rfl⟩,
    ordered_child Q x b hQ.1 hx hb, child_contains Q x b hQ.2 hb⟩

end Bolza.KYFiniteReplay.LengthSplit
