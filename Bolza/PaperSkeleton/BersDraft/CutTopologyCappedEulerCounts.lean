/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Lean.Elab.Tactic.Omega

public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyCappedEulerCounts

open scoped BigOperators

/-- The total Euler and boundary counts only need the upper bound on
each capped Euler count. -/
theorem two_pants_counts_of_cappedEuler_le {n : ℕ} (χ : Fin n → ℤ) (b : Fin n → ℕ)
    (hχ : (∑ k, χ k) = -2) (hb : (∑ k, b k) = 6)
    (hcap : ∀ k, χ k + (b k : ℤ) ≤ 2) (hneg : ∀ k, χ k < 0) :
    n = 2 ∧ ∀ k, χ k = -1 ∧ b k = 3 := by
  have hle : (∑ k, χ k) ≤ ∑ _ : Fin n, (-1 : ℤ) :=
    Finset.sum_le_sum fun k _ => by
      have h := hneg k
      omega
  have hle' : (-2 : ℤ) ≤ -(n : ℤ) := by
    simpa only [hχ, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_neg, mul_one] using hle
  have hsumCap : (∑ k, (χ k + (b k : ℤ))) ≤ ∑ _ : Fin n, (2 : ℤ) :=
    Finset.sum_le_sum fun k _ => hcap k
  rw [Finset.sum_add_distrib, ← Nat.cast_sum, hχ, hb] at hsumCap
  have hge : (-2 : ℤ) + ((6 : ℕ) : ℤ) ≤ (n : ℤ) * 2 := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] using hsumCap
  have hn : n = 2 := by omega
  refine ⟨hn, ?_⟩
  subst n
  rw [Fin.sum_univ_two] at hχ hb
  have hneg₀ := hneg 0
  have hneg₁ := hneg 1
  have hcap₀ := hcap 0
  have hcap₁ := hcap 1
  have h₀ : χ 0 = -1 ∧ b 0 = 3 := ⟨by omega, by omega⟩
  have h₁ : χ 1 = -1 ∧ b 1 = 3 := ⟨by omega, by omega⟩
  intro k
  fin_cases k <;> assumption

end Bolza.PaperSkeleton.BersDraft.CutTopologyCappedEulerCounts
