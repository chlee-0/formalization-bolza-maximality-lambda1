/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYFiniteReplay.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TwistGeometry

open Bolza.PaperSkeleton.RationalBoxes
open Bolza.KYFiniteReplay.Basic

def child (Q : Cell) (cuts : Fin 3 → ℚ) (b : Bits) : Cell :=
  { Q with twists := fun i =>
    if b.bit i then ⟨cuts i, (Q.twists i).hi⟩ else ⟨(Q.twists i).lo, cuts i⟩ }

def children (Q : Cell) (cuts : Fin 3 → ℚ) : List Cell := allBits.map (child Q cuts)

theorem covers (Q : Cell) (cuts : Fin 3 → ℚ) (x : Axis → ℝ) (hQ : Q.active x) :
    ∃ R ∈ children Q cuts, R.active x := by
  classical
  let b := Bits.ofFn (fun i => decide ((cuts i : ℝ) < x (.inr i)))
  have hb (i : Fin 3) : b.bit i = true ↔ (cuts i : ℝ) < x (.inr i) := by
    simp [b, Bits.ofFn_at]
  refine ⟨child Q cuts b, List.mem_map.mpr ⟨b, mem_allBits b, rfl⟩, hQ.1, ?_⟩
  intro axis
  cases axis with
  | inl i => exact hQ.2 (.inl i)
  | inr i =>
    have h : (Q.twists i).contains (x (.inr i)) := hQ.2 (.inr i)
    change ((child Q cuts b).twists i).contains (x (.inr i))
    cases hi : b.bit i
    · have hnot : ¬ (cuts i : ℝ) < x (.inr i) := by
        intro hmid
        have he := (hb i).mpr hmid
        rw [hi] at he
        cases he
      simpa [child, hi, Interval.contains] using And.intro h.1 (le_of_not_gt hnot)
    · simpa [child, hi, Interval.contains] using And.intro ((hb i).mp hi).le h.2

/-- Signed endpoints after the absolute-twist test has restored the sign.
A trim changes a single endpoint of a twist interval. -/
inductive Trim where
  | lower (axis : Fin 3) (endpoint : ℚ)
  | upper (axis : Fin 3) (endpoint : ℚ)

def Trim.axis : Trim → Fin 3
  | .lower i _ | .upper i _ => i

def Trim.endpoint : Trim → ℚ
  | .lower _ q | .upper _ q => q

def Trim.apply (t : Trim) (Q : Cell) : Cell :=
  let updated : Interval :=
    match t with
    | .lower i q => ⟨q, (Q.twists i).hi⟩
    | .upper i q => ⟨(Q.twists i).lo, q⟩
  { Q with twists := (_root_.Function.update Q.twists (Trim.axis t) updated) }

def Trim.removes (t : Trim) (x : Axis → ℝ) : Prop :=
  match t with
  | .lower i q => x (.inr i) < (q : ℝ)
  | .upper i q => (q : ℝ) < x (.inr i)

theorem lower_endpoint_refutes (i : Fin 3) (q : ℚ) (x : Axis → ℝ)
    (score : ℝ → ℝ) (easier : Monotone score) (failure : score q < 0)
    (necessary : 0 ≤ score (x (.inr i))) : ¬ (Trim.lower i q).removes x := by
  intro h
  exact (not_lt_of_ge necessary) ((easier (show x (.inr i) < (q : ℝ) from h).le).trans_lt failure)

theorem upper_endpoint_refutes (i : Fin 3) (q : ℚ) (x : Axis → ℝ)
    (score : ℝ → ℝ) (easier : Antitone score) (failure : score q < 0)
    (necessary : 0 ≤ score (x (.inr i))) : ¬ (Trim.upper i q).removes x := by
  intro h
  exact (not_lt_of_ge necessary) ((easier (show (q : ℝ) < x (.inr i) from h).le).trans_lt failure)

theorem Trim.preserves (t : Trim) (Q : Cell) (x : Axis → ℝ)
    (hQ : Q.active x) (hkeep : ¬ t.removes x) : (t.apply Q).active x := by
  refine ⟨hQ.1, ?_⟩
  intro axis
  cases axis with
  | inl i => exact hQ.2 (.inl i)
  | inr j =>
    have hlo := (hQ.2 (.inr j)).1
    change ((Q.twists j).lo : ℝ) ≤ x (.inr j) at hlo
    have hhi := (hQ.2 (.inr j)).2
    change x (.inr j) ≤ ((Q.twists j).hi : ℝ) at hhi
    change ((t.apply Q).twists j).contains (x (.inr j))
    by_cases hj : j = t.axis
    · subst j
      cases t with
      | lower i q =>
        have h : (q : ℝ) ≤ x (.inr i) := le_of_not_gt hkeep
        simpa [Trim.apply, Trim.axis, Interval.contains] using And.intro h hhi
      | upper i q =>
        have h : x (.inr i) ≤ (q : ℝ) := le_of_not_gt hkeep
        simpa [Trim.apply, Trim.axis, Interval.contains] using And.intro hlo h
    · simpa [Trim.apply, Function.update_of_ne hj, Interval.contains] using And.intro hlo hhi

end Bolza.KYFiniteReplay.TwistGeometry
