/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.Incidence
public import Bolza.ThetaFamily.Dumbbell.Cuffs
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThetaFamily.Dumbbell.RealizeIncidence

open PaperSkeleton.Model PaperSkeleton.Theta
open PaperSkeleton.MetricPants.ActualCollars
open PaperSkeleton.BersDraft.Incidence
open ThetaFamily.Dumbbell.Cuffs

variable {X : GenusTwo} {l : Lengths} {D : PantsDecomposition X l}

private def weight (a b : Bool) : ℕ :=
  (if a = true then 1 else 0) + (if b = true then 1 else 0)

private theorem opposite_loop_tags :
    ∀ a b c d e f : Bool, weight a b + weight c d + weight e f = 3 →
      a ≠ b → c = d → e = f → c ≠ e := by
  intro a b c d e f hc hab hcd hef hce
  subst d
  subst f
  subst e
  cases a <;> cases b <;> cases c <;> simp_all [weight]

/-- The two loop cuffs border different sides. The count is over signed ends,
so each loop contributes two ends to its side. -/
theorem loop_tags_ne (A : Collars D) (hm : ∀ i, Mixed A i ↔ i = 0) :
    tag A (1, false) ≠ tag A (2, false) := by
  have hc := tag_card A true
  rw [Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type, Fin.sum_univ_three] at hc
  have h₁ : ¬ Mixed A 1 := fun h => (by decide +kernel : (1 : Fin 3) ≠ 0) ((hm 1).mp h)
  have h₂ : ¬ Mixed A 2 := fun h => (by decide +kernel : (2 : Fin 3) ≠ 0) ((hm 2).mp h)
  exact opposite_loop_tags _ _ _ _ _ _
    (by simpa only [weight, Fintype.sum_bool, Nat.add_comm] using hc)
    ((hm 0).mpr rfl) (not_ne_iff.mp h₁) (not_ne_iff.mp h₂)

/-- The model side indexed by `b` goes to the actual side incident to loop
`loopIndex b`. In particular both signs of that cuff go to that same side. -/
theorem ordered_sides (A : Collars D) (hm : ∀ i, Mixed A i ↔ i = 0) :
    ∃ B : Bool ≃ Bool, ∀ (b e : Bool),
      tag A (loopIndex b, e) = B b := by
  let f : Bool → Bool := fun b => tag A (loopIndex b, false)
  have hne := loop_tags_ne A hm
  have hf : Function.Injective f := by
    intro a b h
    cases a <;> cases b
    · rfl
    · exact (hne h).elim
    · exact (hne h.symm).elim
    · rfl
  let B : Bool ≃ Bool := Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  refine ⟨B, fun b e => ?_⟩
  change tag A (loopIndex b, e) = tag A (loopIndex b, false)
  cases e
  · rfl
  · have hi : loopIndex b ≠ 0 := by cases b <;> decide +kernel
    have h : ¬ Mixed A (loopIndex b) := fun h => hi ((hm _).mp h)
    exact (not_ne_iff.mp h).symm

/-- The separator occurs once in each pants, with the two actual normal signs
allowed to be in either order. -/
theorem separator_sign (A : Collars D) (hm : ∀ i, Mixed A i ↔ i = 0) (b : Bool) :
    ∃! e : Bool, tag A (0, e) = b := by
  have h : tag A (0, false) ≠ tag A (0, true) := (hm 0).mpr rfl
  let f : Bool → Bool := fun e => tag A (0, e)
  have hi : Function.Injective f := by
    intro e e' he
    cases e <;> cases e'
    · rfl
    · exact (h he).elim
    · exact (h he.symm).elim
    · rfl
  exact (show Function.Bijective f from ⟨hi, Finite.injective_iff_surjective.mp hi⟩).existsUnique b

end Bolza.ThetaFamily.Dumbbell.RealizeIncidence
