/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.LengthPolarization
import Mathlib.Data.Fintype.Prod

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialLengthPolarization

open Analytic (eval)
open LengthPolarization (eval_center polarEval)
open PaperSkeleton.Theta (Triple)
open scoped BigOperators

private theorem weighted_square_le {ι : Type*} [Fintype ι]
    (w h : ι → ℝ) (m : ℝ) (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1)
    (hm : ∑ i, w i * h i = m) : m ^ 2 ≤ ∑ i, w i * h i ^ 2 := by
  have hVariance : 0 ≤ ∑ i, w i * (h i - m) ^ 2 :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hw₀ i) (sq_nonneg _)
  have hExpand : (∑ i, w i * (h i - m) ^ 2) = (∑ i, w i * h i ^ 2) - m ^ 2 := by
    calc
      _ = ∑ i, (w i * h i ^ 2 - (2 * m) * (w i * h i) + m ^ 2 * w i) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hm,
          ← Finset.mul_sum, hw₁]
        ring
  linarith only [hVariance, hExpand]

/-- For a fixed trial column, polarize both contracted rows before
squaring the signed mean. The convex pair weights control the resulting
centered row with the positive coefficient of that same block. -/
theorem centered_le_of_pair_bounds {ι : Type*} [Fintype ι]
    (P H : Fin 10 → ℝ) (v : ι → Triple) (w : ι → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {β upper : ℝ} (hβ : 0 ≤ β)
    (hPairs : ∀ i j, polarEval P (v i) (v j) + β * (polarEval H (v i) (v j)) ^ 2 ≤ upper) :
    let x : Triple := fun k => ∑ i, w i * v i k
    eval P x + β * (eval H x) ^ 2 ≤ upper := by
  let x : Triple := fun k => ∑ i, w i * v i k
  let W (p : ι × ι) := w p.1 * w p.2
  let hp (p : ι × ι) := polarEval H (v p.1) (v p.2)
  let pp (p : ι × ι) := polarEval P (v p.1) (v p.2)
  have hW₀ (p : ι × ι) : 0 ≤ W p := mul_nonneg (hw₀ p.1) (hw₀ p.2)
  have hW₁ : ∑ p, W p = 1 := by
    simp only [W, Fintype.sum_prod_type, ← Finset.mul_sum, hw₁, mul_one]
  have hMean : ∑ p, W p * hp p = eval H x := by
    simpa only [Fintype.sum_prod_type, W, hp, x] using (eval_center H v w hw₁).symm
  have hQuad : ∑ p, W p * pp p = eval P x := by
    simpa only [Fintype.sum_prod_type, W, pp, x] using (eval_center P v w hw₁).symm
  have hSquare := mul_le_mul_of_nonneg_left (weighted_square_le W hp (eval H x) hW₀ hW₁ hMean) hβ
  change eval P x + β * (eval H x) ^ 2 ≤ upper
  calc
    _ ≤ ∑ p, W p * (pp p + β * hp p ^ 2) := by
      simp only [mul_add, Finset.sum_add_distrib, hQuad]
      have hComm : ∀ p : ι × ι, W p * (β * hp p ^ 2) = β * (W p * hp p ^ 2) :=
        fun p => by ring
      simp_rw [hComm, ← Finset.mul_sum]
      exact add_le_add le_rfl hSquare
    _ ≤ ∑ p, W p * upper := Finset.sum_le_sum fun p _ =>
      mul_le_mul_of_nonneg_left (hPairs p.1 p.2) (hW₀ p)
    _ = upper := by rw [← Finset.sum_mul, hW₁, one_mul]

end Bolza.KYFiniteReplay.TrialLengthPolarization

#print axioms Bolza.KYFiniteReplay.TrialLengthPolarization.centered_le_of_pair_bounds
