/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

noncomputable section

namespace Bolza.KYFiniteReplay.PhaseConvexity

open scoped BigOperators

private theorem weighted_square_le (w v : Fin 3 → ℝ) (r : ℝ)
    (hn : ∀ j, 0 ≤ w j) (hs : (∑ j, w j) = 1) (hr : (∑ j, w j * v j) = r) :
    r ^ 2 ≤ ∑ j, w j * v j ^ 2 := by
  have hterm (j : Fin 3) : 0 ≤ w j * (v j - r) ^ 2 := mul_nonneg (hn j) (sq_nonneg _)
  have hnonneg : 0 ≤ ∑ j, w j * (v j - r) ^ 2 := by
    simpa only [Fin.sum_univ_three] using add_nonneg (add_nonneg (hterm 0) (hterm 1)) (hterm 2)
  have hIdentity : (∑ j, w j * v j ^ 2) - r ^ 2 = ∑ j, w j * (v j - r) ^ 2 := by
    simp only [Fin.sum_univ_three] at hs hr ⊢
    linear_combination 2 * r * hr - r ^ 2 * hs
  linarith only [hIdentity, hnonneg]

/-- Varying one phase gives a polynomial without a mixed cosine-sine term. -/
def value (A B L M C : ℝ) (p : ℝ × ℝ) : ℝ :=
  A * p.1 ^ 2 + B * p.2 ^ 2 + L * p.1 + M * p.2 + C

theorem value_le_weighted (A B L M C : ℝ) (p : ℝ × ℝ)
    (v : Fin 3 → ℝ × ℝ) (w : Fin 3 → ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hn : ∀ j, 0 ≤ w j) (hs : (∑ j, w j) = 1)
    (hx : (∑ j, w j * (v j).1) = p.1) (hy : (∑ j, w j * (v j).2) = p.2) :
    value A B L M C p ≤ ∑ j, w j * value A B L M C (v j) := by
  have hSquareX := mul_le_mul_of_nonneg_left (weighted_square_le w (fun j => (v j).1)
    p.1 hn hs hx) hA
  have hSquareY := mul_le_mul_of_nonneg_left (weighted_square_le w (fun j => (v j).2)
    p.2 hn hs hy) hB
  calc
    _ ≤ A * (∑ j, w j * (v j).1 ^ 2) + B * (∑ j, w j * (v j).2 ^ 2) +
        L * p.1 + M * p.2 + C := by
      unfold value
      linarith only [hSquareX, hSquareY]
    _ = _ := by
      simp only [value, Fin.sum_univ_three] at hs hx hy ⊢
      linear_combination -L * hx - M * hy - C * hs

private theorem exists_vertex_le (f : (Fin 3 → ℝ × ℝ) → ℝ) (p : Fin 3 → ℝ × ℝ)
    (i : Fin 3) (v : Fin 3 → ℝ × ℝ) (w : Fin 3 → ℝ)
    (hn : ∀ j, 0 ≤ w j) (hs : (∑ j, w j) = 1)
    (hx : (∑ j, w j * (v j).1) = (p i).1) (hy : (∑ j, w j * (v j).2) = (p i).2)
    (hForm : ∃ A B L M C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ r, f (Function.update p i r) = value A B L M C r) :
    ∃ j, f p ≤ f (Function.update p i (v j)) := by
  obtain ⟨A, B, L, M, C, hA, hB, hValue⟩ := hForm
  have hSelf : Function.update p i (p i) = p := by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]
  have hUpper := value_le_weighted A B L M C (p i) v w hA hB hn hs hx hy
  simp_rw [← hValue] at hUpper
  rw [hSelf] at hUpper
  let score (j : Fin 3) := f (Function.update p i (v j))
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ score Finset.univ_nonempty
  have hTerm (j : Fin 3) : w j * score j ≤ w j * score k :=
    mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (hn j)
  have hSum : (∑ j, w j * score j) ≤ ∑ j, w j * score k := by
    simpa only [Fin.sum_univ_three] using add_le_add (add_le_add (hTerm 0) (hTerm 1)) (hTerm 2)
  rw [← Finset.sum_mul, hs, one_mul] at hSum
  exact ⟨k, hUpper.trans hSum⟩

/-- Separate convexity bounds the score by one of the 27 triangle choices. -/
theorem three_vertices (f : (Fin 3 → ℝ × ℝ) → ℝ) (p : Fin 3 → ℝ × ℝ)
    (vertices : Fin 3 → Fin 3 → ℝ × ℝ) (weights : Fin 3 → Fin 3 → ℝ)
    (hn : ∀ i j, 0 ≤ weights i j) (hs : ∀ i, (∑ j, weights i j) = 1)
    (hx : ∀ i, (∑ j, weights i j * (vertices i j).1) = (p i).1)
    (hy : ∀ i, (∑ j, weights i j * (vertices i j).2) = (p i).2)
    (hForm : ∀ q i, ∃ A B L M C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ r, f (Function.update q i r) = value A B L M C r) :
    ∃ pick : Fin 3 → Fin 3, f p ≤ f (fun i => vertices i (pick i)) := by
  obtain ⟨a, ha⟩ := exists_vertex_le f p 0 (vertices 0) (weights 0) (hn 0) (hs 0)
    (hx 0) (hy 0) (hForm p 0)
  let q := Function.update p 0 (vertices 0 a)
  have hq : q 1 = p 1 := by simp [q]
  obtain ⟨b, hb⟩ := exists_vertex_le f q 1 (vertices 1) (weights 1) (hn 1) (hs 1)
    (by rw [hq]; exact hx 1) (by rw [hq]; exact hy 1) (hForm q 1)
  let r := Function.update q 1 (vertices 1 b)
  have hr : r 2 = p 2 := by simp [r, q]
  obtain ⟨c, hc⟩ := exists_vertex_le f r 2 (vertices 2) (weights 2) (hn 2) (hs 2)
    (by rw [hr]; exact hx 2) (by rw [hr]; exact hy 2) (hForm r 2)
  have hPick : Function.update r 2 (vertices 2 c) = (fun i => vertices i (![a, b, c] i)) := by
    funext i
    fin_cases i <;> simp [r, q, Function.update_apply] <;> rfl
  refine ⟨![a, b, c], ?_⟩
  rw [← hPick]
  exact ha.trans (hb.trans hc)

end Bolza.KYFiniteReplay.PhaseConvexity

#print axioms Bolza.KYFiniteReplay.PhaseConvexity.value_le_weighted
#print axioms Bolza.KYFiniteReplay.PhaseConvexity.three_vertices
