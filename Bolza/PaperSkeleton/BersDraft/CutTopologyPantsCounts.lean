/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyPantsCounts

open scoped BigOperators

/-- The signed cuffs contribute six boundary circles in total, including
both copies of each self-glued cuff. -/
theorem boundary_count_sum {n : ℕ} (incident : Fin 3 × Bool → Fin n) :
    (∑ k, Nat.card {q : Fin 3 × Bool // incident q = k}) = 6 := by
  classical
  simpa [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_bool] using
    Fintype.card_congr (Equiv.sigmaFiberEquiv incident)

/-- The Euler sum, negative component counts and six signed boundaries
force exactly two components with the pants counts. -/
theorem two_pants_counts {n : ℕ} (χ : Fin n → ℤ) (g b : Fin n → ℕ)
    (hχ : (∑ k, χ k) = -2) (hb : (∑ k, b k) = 6)
    (he : ∀ k, χ k = 2 - 2 * (g k : ℤ) - (b k : ℤ)) (hneg : ∀ k, χ k < 0) :
    n = 2 ∧ ∀ k, χ k = -1 ∧ b k = 3 := by
  have hle : (∑ k, χ k) ≤ ∑ _ : Fin n, (-1 : ℤ) :=
    Finset.sum_le_sum fun k _ => by
      have hk := hneg k
      omega
  have hle' : (-2 : ℤ) ≤ -(n : ℤ) := by
    simpa only [hχ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_neg, mul_one] using hle
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    simp at hb
  have hn1 : n ≠ 1 := by
    intro h
    subst n
    rw [Fin.sum_univ_one] at hχ hb
    have he0 := he 0
    omega
  have hn : n = 2 := by omega
  refine ⟨hn, ?_⟩
  subst n
  rw [Fin.sum_univ_two] at hχ hb
  have hneg0 := hneg 0
  have hneg1 := hneg 1
  have he0 := he 0
  have he1 := he 1
  have h0 : χ 0 = -1 ∧ b 0 = 3 := ⟨by omega, by omega⟩
  have h1 : χ 1 = -1 ∧ b 1 = 3 := ⟨by omega, by omega⟩
  intro k
  fin_cases k <;> assumption

end Bolza.PaperSkeleton.BersDraft.CutTopologyPantsCounts
