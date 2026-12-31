/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Dumbbell.Quotient
import Mathlib.Tactic.Abel

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeTwist

open PaperSkeleton.Theta (Lengths Triple)
open ThetaFamily.Dumbbell.Cuffs ThetaFamily.Dumbbell.Quotient

private theorem endPoint_true_shift (l : Lengths) (t : Triple) (i : Fin 3)
    (s : AddCircle (l.val i)) :
    endPoint l t i true s = endPoint l 0 i true (s - (t i : AddCircle (l.val i))) := by
  have h : endParameter l t i true s =
      endParameter l 0 i true (s - (t i : AddCircle (l.val i))) := by
    change circleCast (end_period l i true).symm ((t i : AddCircle (l.val i)) - s) =
      circleCast (end_period l i true).symm
        (((0 : ℝ) : AddCircle (l.val i)) - (s - (t i : AddCircle (l.val i))))
    congr 1
    rw [AddCircle.coe_zero]
    abel
  unfold endPoint
  rw [h]

variable {l : Lengths} {Y : Type*}

/-- Arclength formulas after orienting the model pants. The sign change on
the second end is already present in `endPoint l 0 i true`. -/
def EndArclength (f : Representatives l → Y) (cuff : ∀ i, AddCircle (l.val i) → Y)
    (a : Fin 3 → Bool → ℝ) : Prop :=
  ∀ (i : Fin 3) (e : Bool) (s : AddCircle (l.val i)),
    f (endPoint l 0 i e s) = cuff i ((a i e : AddCircle (l.val i)) + s)

/-- Once the two signed arclength formulas are known, their offsets give
the literal DB1 fold, including when the two ends belong to one pants. -/
theorem twist_end_values (f : Representatives l → Y) (cuff : ∀ i, AddCircle (l.val i) → Y)
    (a : Fin 3 → Bool → ℝ) (ha : EndArclength f cuff a) :
    let t : Triple := fun i => a i true - a i false
    ∀ (i : Fin 3) (e : Bool) (s : AddCircle (l.val i)),
      f (endPoint l t i e s) = cuff i ((a i false : AddCircle (l.val i)) + s) := by
  dsimp only
  intro i e s
  cases e
  · exact ha i false s
  · rw [endPoint_true_shift, ha, AddCircle.coe_sub]
    congr 1
    abel

/-- Exact fibers of the projection from the two pants. The collision
hypothesis names the two copies of a cuff before choosing any twist. -/
theorem fiber_eq_of_endArclength (f : Representatives l → Y)
    (cuff : ∀ i, AddCircle (l.val i) → Y) (hcuff : ∀ i, Function.Injective (cuff i))
    (a : Fin 3 → Bool → ℝ) (ha : EndArclength f cuff a)
    (hcollision : ∀ x y, f x = f y → x = y ∨
      ∃ (i : Fin 3) (e : Bool) (s u : AddCircle (l.val i)),
        x = endPoint l 0 i e s ∧ y = endPoint l 0 i (!e) u) :
    let t : Triple := fun i => a i true - a i false
    ∀ x y, f x = f y ↔ x = y ∨ Paired l t x y := by
  dsimp only
  let t : Triple := fun i => a i true - a i false
  have hf (i : Fin 3) (e : Bool) (s : AddCircle (l.val i)) :
      f (endPoint l t i e s) = cuff i ((a i false : AddCircle (l.val i)) + s) :=
    twist_end_values f cuff a ha i e s
  have hshift (i : Fin 3) (e : Bool) (s : AddCircle (l.val i)) :
      endPoint l 0 i e s = endPoint l t i e (if e then s + (t i : AddCircle (l.val i)) else s) := by
    cases e
    · rfl
    · change endPoint l 0 i true s = endPoint l t i true (s + (t i : AddCircle (l.val i)))
      rw [endPoint_true_shift l t i (s + (t i : AddCircle (l.val i))), add_sub_cancel_right]
  intro x y
  constructor
  · intro h
    rcases hcollision x y h with hxy | ⟨i, e, s, u, rfl, rfl⟩
    · exact Or.inl hxy
    · rw [hshift i e s, hshift i (!e) u] at h ⊢
      rw [hf i e, hf i (!e)] at h
      have he := hcuff i h
      exact Or.inr ⟨i, e, _, rfl, congrArg (endPoint l t i (!e)) (add_left_cancel he).symm⟩
  · rintro (rfl | ⟨i, e, s, rfl, rfl⟩)
    · rfl
    · exact (hf i e s).trans (hf i (!e) s).symm

end Bolza.ThetaFamily.Dumbbell.RealizeTwist
