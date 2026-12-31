/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialLengthPolarization
import Bolza.KYFiniteReplay.TrialPhaseMatrix

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialPolarMatrix

open Analytic (Basis Coefficients eval lowerEntry monomial)
open LengthPolarization (polarEval polarMonomial)
open PaperSkeleton.Theta (Triple)
open TrialPhaseMatrix (bilinear)
open scoped BigOperators

/-- The uncentered matrix coefficients use the same lower entries as
`Coefficients.matrix`. Mixed parity entries vanish. -/
def row (a : Coefficients) : Basis → Basis → Fin 10 → ℝ
  | .inl i, .inl j => a.P (.inl (lowerEntry i j))
  | .inr i, .inr j => a.P (.inr (lowerEntry i j))
  | .inl _, .inr _ | .inr _, .inl _ => fun _ => 0

private def pairedMean (a : Coefficients) (v w : Triple) : Basis → ℝ
  | .inl i => polarEval (a.H i) v w
  | .inr _ => 0

/-- Polarize the matrix rows and the signed mean at this length pair.
The same centering coefficient is used for every entry and length pair. -/
def centered (a : Coefficients) (v w : Triple) (β : ℝ) (i j : Basis) : ℝ :=
  polarEval (row a i j) v w + β * pairedMean a v w i * pairedMean a v w j

theorem even_odd (a : Coefficients) (v w : Triple) (β : ℝ) (i : Fin 5) (j : Fin 3) :
    centered a v w β (.inl i) (.inr j) = 0 := by
  simp [centered, row, polarEval, pairedMean]

theorem odd_even (a : Coefficients) (v w : Triple) (β : ℝ) (i : Fin 3) (j : Fin 5) :
    centered a v w β (.inr i) (.inl j) = 0 := by
  simp [centered, row, polarEval, pairedMean]

private theorem lower_entry_swap {n : Nat} (i j : Fin n) : lowerEntry i j = lowerEntry j i := by
  apply Subtype.ext
  exact Prod.ext (max_comm _ _) (min_comm _ _)

theorem centered_symmetric (a : Coefficients) (v w : Triple) (β : ℝ) (i j : Basis) :
    centered a v w β i j = centered a v w β j i := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      simp only [centered, row, pairedMean, lower_entry_swap]
      ring
    | inr j => rw [even_odd, odd_even]
  | inr i =>
    cases j with
    | inl j => rw [odd_even, even_odd]
    | inr j => simp only [centered, row, pairedMean, lower_entry_swap]

theorem centered_swap (a : Coefficients) (v w : Triple) (β : ℝ) (i j : Basis) :
    centered a v w β i j = centered a w v β i j := by
  cases i <;> cases j <;> simp only [centered, pairedMean, LengthPolarization.polarEval_comm]

private def contractedP (a : Coefficients) (y : Basis → ℝ) (k : Fin 10) : ℝ :=
  ∑ p : Basis × Basis, (y p.1 * y p.2) * row a p.1 p.2 k

private def contractedH (a : Coefficients) (y : Basis → ℝ) (k : Fin 10) : ℝ :=
  ∑ i : Fin 5, y (.inl i) * a.H i k

private theorem commute_contraction {ι : Type*} [Fintype ι]
    (r : ι → Fin 10 → ℝ) (d : Fin 10 → ℝ) (w : ι → ℝ) :
    (∑ k, (∑ i, w i * r i k) * d k) = ∑ i, w i * ∑ k, r i k * d k := by
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

private theorem contract_matrix (a : Coefficients) (y : Basis → ℝ) (d : Fin 10 → ℝ) :
    (∑ k, contractedP a y k * d k) = bilinear (fun i j => ∑ k, row a i j k * d k) y y := by
  unfold contractedP bilinear
  rw [commute_contraction, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

private theorem eval_matrix_row (a : Coefficients) (x : Triple) (i j : Basis) :
    eval (row a i j) x = a.matrix x i j := by
  cases i <;> cases j <;> simp [eval, row, Coefficients.matrix]

private theorem eval_contractedP (a : Coefficients) (y : Basis → ℝ) (x : Triple) :
    eval (contractedP a y) x = a.quadratic x y := by
  change (∑ k, contractedP a y k * monomial x k) = _
  rw [contract_matrix]
  change bilinear (fun i j => eval (row a i j) x) y y = _
  simp only [eval_matrix_row, bilinear, Coefficients.quadratic]

private theorem eval_contractedH (a : Coefficients) (y : Basis → ℝ) (x : Triple) :
    eval (contractedH a y) x = a.mean x y := by
  unfold eval contractedH Coefficients.mean
  rw [commute_contraction]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem bilinear_outer (y H : Basis → ℝ) (β : ℝ) :
    bilinear (fun i j => β * H i * H j) y y = β * (∑ i, y i * H i) ^ 2 := by
  unfold bilinear
  calc
    _ = ∑ i, ∑ j, (β * (y i * H i)) * (y j * H j) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = ∑ i, (β * (y i * H i)) * ∑ j, y j * H j := by simp only [Finset.mul_sum]
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum]; ring

theorem centered_score (a : Coefficients) (v w : Triple) (β : ℝ) (y : Basis → ℝ) :
    bilinear (centered a v w β) y y =
      polarEval (contractedP a y) v w + β * (polarEval (contractedH a y) v w) ^ 2 := by
  have hMean : (∑ i, y i * pairedMean a v w i) = polarEval (contractedH a y) v w := by
    simp only [Fintype.sum_sum_type, pairedMean, mul_zero, Finset.sum_const_zero, add_zero]
    unfold polarEval contractedH
    exact (commute_contraction a.H (polarMonomial v w) (fun i => y (.inl i))).symm
  calc
    _ = bilinear (fun i j => polarEval (row a i j) v w) y y +
        bilinear (fun i j => β * pairedMean a v w i * pairedMean a v w j) y y := by
      simp only [bilinear, centered, mul_add, add_mul, Finset.sum_add_distrib]
    _ = _ := by
      rw [bilinear_outer, hMean]
      have hP := (contract_matrix a y (polarMonomial v w)).symm
      exact congrArg (fun s => s + β * polarEval (contractedH a y) v w ^ 2) hP

/-- Every upper bound for the centered scores at ordered length pairs
also bounds the actual score at their convex combination. -/
theorem centered_le_of_pairs {ι : Type*} [Fintype ι]
    (a : Coefficients) (y : Basis → ℝ) (v : ι → Triple) (w : ι → ℝ)
    (hw₀ : ∀ i, 0 ≤ w i) (hw₁ : ∑ i, w i = 1) {β upper : ℝ} (hβ : 0 ≤ β)
    (hPairs : ∀ i j, bilinear (centered a (v i) (v j) β) y y ≤ upper) :
    let x : Triple := fun k => ∑ i, w i * v i k
    a.quadratic x y + β * (a.mean x y) ^ 2 ≤ upper := by
  have h := TrialLengthPolarization.centered_le_of_pair_bounds (contractedP a y) (contractedH a y)
    v w hw₀ hw₁ hβ (by
      intro i j
      rw [← centered_score]
      exact hPairs i j)
  simpa only [eval_contractedP, eval_contractedH] using h

end Bolza.KYFiniteReplay.TrialPolarMatrix

#print axioms Bolza.KYFiniteReplay.TrialPolarMatrix.even_odd
#print axioms Bolza.KYFiniteReplay.TrialPolarMatrix.odd_even
#print axioms Bolza.KYFiniteReplay.TrialPolarMatrix.centered_score
#print axioms Bolza.KYFiniteReplay.TrialPolarMatrix.centered_le_of_pairs
#print axioms Bolza.KYFiniteReplay.TrialPolarMatrix.centered_symmetric
#print axioms Bolza.KYFiniteReplay.TrialPolarMatrix.centered_swap
