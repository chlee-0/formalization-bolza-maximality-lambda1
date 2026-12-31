/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Real.Basic
import Mathlib.Tactic.ByContra

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.SurfaceTheta.WeightedDeficit
open scoped BigOperators

/-- A negative weighted deficit gives a positive-mass trial below the test value. -/
theorem lt_test_of_weighted_deficit {n : ℕ} (weight energy mass : Fin n → ℝ)
    (value test : ℝ) (weight_nonneg : ∀ i, 0 ≤ weight i)
    (rayleigh : ∀ i, 0 ≤ energy i ∧ 0 ≤ mass i ∧ (0 < mass i → value ≤ energy i / mass i))
    (negative : (∑ i, weight i * (energy i - test * mass i)) < 0) : value < test := by
  have hneg : ∃ i, energy i - test * mass i < 0 := by
    by_contra hn
    have hnn : 0 ≤ ∑ i, weight i * (energy i - test * mass i) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (weight_nonneg i) (le_of_not_gt fun hi => hn ⟨i, hi⟩)
    exact negative.not_ge hnn
  obtain ⟨i, hi⟩ := hneg
  obtain ⟨he, hm, hRayleigh⟩ := rayleigh i
  have hpos : 0 < mass i := by
    apply lt_of_le_of_ne hm
    intro hz
    rw [← hz, mul_zero, sub_zero] at hi
    exact hi.not_ge he
  exact (hRayleigh hpos).trans_lt ((div_lt_iff₀ hpos).mpr (sub_neg.mp hi))

end Bolza.PaperSkeleton.SurfaceTheta.WeightedDeficit
