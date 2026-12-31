/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Real.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Fin.Basic

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.RationalBoxes


abbrev Axis := Fin 3 ⊕ Fin 3

structure Box where
  lo : Axis → ℚ
  hi : Axis → ℚ

def Box.contains (Q : Box) (x : Axis → ℝ) : Prop :=
  ∀ i, (Q.lo i : ℝ) ≤ x i ∧ x i ≤ (Q.hi i : ℝ)

def Box.left (Q : Box) (i : Axis) (q : ℚ) : Box :=
  ⟨Q.lo, Function.update Q.hi i q⟩

def Box.right (Q : Box) (i : Axis) (q : ℚ) : Box :=
  ⟨Function.update Q.lo i q, Q.hi⟩

def Box.mirror (Q : Box) : Box :=
  ⟨Sum.elim (Q.lo ∘ Sum.inl) (fun i => -Q.hi (.inr i)),
   Sum.elim (Q.hi ∘ Sum.inl) (fun i => -Q.lo (.inr i))⟩

def Box.Inside (Q R : Box) : Prop := ∀ i, R.lo i ≤ Q.lo i ∧ Q.hi i ≤ R.hi i

theorem Box.contains_of_inside {Q R : Box} {x : Axis → ℝ}
    (h : Q.Inside R) (hx : Q.contains x) : R.contains x := by
  intro i
  have hlo : (R.lo i : ℝ) ≤ Q.lo i := Rat.cast_le.mpr (h i).1
  have hhi : (Q.hi i : ℝ) ≤ R.hi i := Rat.cast_le.mpr (h i).2
  exact ⟨hlo.trans (hx i).1, (hx i).2.trans hhi⟩

/-- A successful exact check, after expansion of any acyclic manifest
references. Acceptance uses rational endpoint containment and interior splits. -/
inductive Verified (terminal : Box → Prop) : Box → Prop
  | accept (Q R : Box) : Q.Inside R → terminal R → Verified terminal Q
  | split (Q : Box) (i : Axis) (q : ℚ) : Q.lo i < q → q < Q.hi i →
      Verified terminal (Q.left i q) → Verified terminal (Q.right i q) →
      Verified terminal Q

theorem in_split {Q : Box} {x : Axis → ℝ} (hx : Q.contains x) (i : Axis) (q : ℚ) :
    (Q.left i q).contains x ∨ (Q.right i q).contains x := by
  by_cases h : x i ≤ (q : ℝ)
  · left
    intro j
    by_cases hj : j = i
    · subst j
      simpa [Box.left] using And.intro (hx i).1 h
    · simpa [Box.left, Function.update_of_ne hj] using hx j
  · right
    intro j
    by_cases hj : j = i
    · subst j
      simpa [Box.right] using And.intro (le_of_lt (lt_of_not_ge h)) (hx i).2
    · simpa [Box.right, Function.update_of_ne hj] using hx j

def ThetaVerifier : Prop :=
  ∀ (terminal : Box → Prop) (Q : Box), Verified terminal Q →
    ∀ x, Q.contains x → ∃ R, terminal R ∧ R.contains x

theorem theta_verifier : ThetaVerifier := by
  intro terminal Q h
  induction h with
  | accept Q R hQR hR =>
    exact fun _ hx => ⟨R, hR, Box.contains_of_inside hQR hx⟩
  | split Q i q _ _ _ _ ihl ihr =>
    intro x hx
    exact (in_split hx i q).elim (ihl x) (ihr x)

end Bolza.PaperSkeleton.RationalBoxes
