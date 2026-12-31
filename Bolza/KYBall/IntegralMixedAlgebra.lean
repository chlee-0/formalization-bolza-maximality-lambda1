/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Budgets

noncomputable section

namespace Bolza.KYBall.IntegralMixedAlgebra

open scoped BigOperators

/-- The native cycle and the exchange of the first two axes reduce the mixed
entries to a diagonal and an off-diagonal value. -/
theorem entries (M : Fin 3 → Fin 3 → ℝ) (b : ℝ) (h00 : M 0 0 = b)
    (hc : ∀ i j, M i j = M (i + 2) (j + 2)) (hs : M 0 1 = M 1 0)
    (hsum : M 0 0 + M 0 1 + M 0 2 = 0) (i j : Fin 3) :
    M i j = if i = j then b else -b / 2 := by
  have h11 : M 1 1 = M 0 0 := hc 1 1
  have h22 : M 2 2 = M 1 1 := hc 2 2
  have h02 : M 0 2 = M 2 1 := hc 0 2
  have h20 : M 2 0 = M 1 2 := hc 2 0
  have h21 : M 2 1 = M 1 0 := hc 2 1
  have h12 : M 1 2 = M 0 1 := hc 1 2
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl]
    fin_cases i
    · exact h00
    · exact h11.trans h00
    · exact h22.trans (h11.trans h00)
  · rw [if_neg hij]
    have h01 : M 0 1 = -b / 2 := by linarith only [hsum, h00, h02, h21, hs]
    have h10 := hs.symm.trans h01
    have h21' := h21.trans h10
    have h12' := h12.trans h01
    fin_cases i <;> fin_cases j <;> norm_num [Fin.ext_iff] at hij
    · exact h01
    · exact h02.trans h21'
    · exact h10
    · exact h12'
    · exact h20.trans h12'
    · exact h21'

/-- The scalar contraction of the mixed entries against the KY weights. -/
theorem weighted_entries (U : Budgets.Mat) (hU : ∀ i, U i i = 0)
    (x : Budgets.Triple) (b : ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, (1 + U) i j *
      (-(x i * x j) * (if i = j then b else -b / 2))) =
      -b * (TraceQuadSlot.sq x - Budgets.quad U x / 2) := by
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3,
        ((if i = j then -b * x i ^ 2 else 0) + b / 2 * (U i j * x i * x j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst j
        simp only [Matrix.add_apply, Matrix.one_apply_eq, hU, add_zero, zero_mul, if_pos rfl,
          if_true] <;> ring
      · simp only [Matrix.add_apply, Matrix.one_apply_ne hij, zero_add, if_neg hij]
        ring
    _ = _ := by
      have hrow (i : Fin 3) :
          (∑ j : Fin 3, ((if i = j then -b * x i ^ 2 else 0) + b / 2 * (U i j * x i * x j))) =
            -b * x i ^ 2 + b / 2 * ∑ j : Fin 3, U i j * x i * x j := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq',
          Finset.mem_univ, if_true, ← Finset.mul_sum]
      simp only [hrow, Finset.sum_add_distrib, ← Finset.mul_sum]
      unfold TraceQuadSlot.sq Budgets.quad
      ring

end Bolza.KYBall.IntegralMixedAlgebra
