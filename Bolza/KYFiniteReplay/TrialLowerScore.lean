/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialEntryIntervals
import Bolza.KYFiniteReplay.TrialPhaseMatrix

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialLowerScore

open Analytic (Basis)
open S33PsiIntervalArithmetic (Interval)
open scoped BigOperators

private def lowerSum {n : Nat} (f : Fin n → Fin n → ℚ) : ℚ :=
  (∑ i, f i i) + 2 * (∑ i, ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j)

private theorem sum_triangle {n : Nat} (f : Fin n → Fin n → ℝ)
    (hSymm : ∀ i j, f i j = f j i) :
    (∑ i, ∑ j, f i j) =
      (∑ i, f i i) + 2 * (∑ i, ∑ j ∈ Finset.univ.filter (fun j => j < i), f i j) := by
  have hSwap : (∑ i, ∑ j, if i < j then f i j else 0) =
      ∑ i, ∑ j, if j < i then f i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [hSymm j i]
  have hSplit (i j : Fin n) : f i j =
      (if j = i then f i j else 0) + (if j < i then f i j else 0) +
      (if i < j then f i j else 0) := by
    rcases lt_trichotomy j i with h | h | h
    · simp [h, h.ne, not_lt_of_ge h.le]
    · subst j
      simp
    · simp [h, h.ne', not_lt_of_ge h.le]
  calc
    _ = ∑ i, ∑ j, ((if j = i then f i j else 0) + (if j < i then f i j else 0) +
        (if i < j then f i j else 0)) :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hSplit i j
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_filter, hSwap]
      ring

private def termUpper (M : Basis → Basis → Interval) (y : Basis → Interval) (i j : Basis) : ℚ :=
  (((y i).mul (M i j)).mul (y j)).hi

/-- Score bound using only the 15 even and six odd lower entries.
Off-diagonal terms occur twice in the symmetric quadratic form. -/
def upper (M : Basis → Basis → Interval) (y : Basis → Interval) : ℚ :=
  lowerSum (fun i j => termUpper M y (.inl i) (.inl j)) +
    lowerSum (fun i j => termUpper M y (.inr i) (.inr j))

private theorem sum_le_lowerSum {n : Nat} (f : Fin n → Fin n → ℝ) (b : Fin n → Fin n → ℚ)
    (hSymm : ∀ i j, f i j = f j i) (h : ∀ i j, f i j ≤ (b i j : ℝ)) :
    (∑ i, ∑ j, f i j) ≤ (lowerSum b : ℝ) := by
  rw [sum_triangle f hSymm]
  simp only [lowerSum, Rat.cast_sum, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
  exact add_le_add (Finset.sum_le_sum fun i _ => h i i)
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h i j) (by norm_num))

theorem bilinear_le_upper {M : Basis → Basis → Interval} {y : Basis → Interval}
    {A : Basis → Basis → ℝ} {v : Basis → ℝ}
    (hSymm : ∀ i j, A i j = A j i)
    (hEvenOdd : ∀ i j, A (.inl i) (.inr j) = 0)
    (hOddEven : ∀ i j, A (.inr i) (.inl j) = 0)
    (hM : ∀ i j, (M i j).Contains (A i j)) (hy : ∀ i, (y i).Contains (v i)) :
    TrialPhaseMatrix.bilinear A v v ≤ (upper M y : ℝ) := by
  let f (i j : Basis) := v i * A i j * v j
  have hSymm' (i j : Basis) : f i j = f j i := by
    dsimp only [f]
    rw [hSymm i j]
    ring
  have hTerm (i j : Basis) : f i j ≤ (termUpper M y i j : ℝ) :=
    (Interval.contains_mul (Interval.contains_mul (hy i) (hM i j)) (hy j)).2
  have hEven := sum_le_lowerSum (fun i j => f (.inl i) (.inl j))
    (fun i j => termUpper M y (.inl i) (.inl j))
    (fun i j => hSymm' (.inl i) (.inl j)) (fun i j => hTerm (.inl i) (.inl j))
  have hOdd := sum_le_lowerSum (fun i j => f (.inr i) (.inr j))
    (fun i j => termUpper M y (.inr i) (.inr j))
    (fun i j => hSymm' (.inr i) (.inr j)) (fun i j => hTerm (.inr i) (.inr j))
  simpa only [TrialPhaseMatrix.bilinear, Fintype.sum_sum_type, hEvenOdd, hOddEven,
    mul_zero, zero_mul, Finset.sum_const_zero, add_zero, zero_add, upper, Rat.cast_add, f] using
    add_le_add hEven hOdd

/-- Swapping the two length vertices leaves each rational row unchanged. -/
theorem polar_interval_swap (row : Fin 10 → Basic.Interval) (v w : Fin 3 → ℚ) :
    LengthIntervals.polarInterval row v w = LengthIntervals.polarInterval row w v := by
  have h (k : Fin 10) : LengthPolarization.polarMonomial v w k =
      LengthPolarization.polarMonomial w v k := by
    unfold LengthPolarization.polarMonomial
    rw [add_comm]
  unfold LengthIntervals.polarInterval
  simp only [h]

theorem matrix_swap (B : Analytic.Block) (β : Basic.Interval) (v w : Fin 3 → ℚ) (i j : Basis) :
    TrialEntryIntervals.matrix B β v w i j = TrialEntryIntervals.matrix B β w v i j := by
  cases i <;> cases j <;> simp only [TrialEntryIntervals.matrix, polar_interval_swap]

end Bolza.KYFiniteReplay.TrialLowerScore

#print axioms Bolza.KYFiniteReplay.TrialLowerScore.bilinear_le_upper
#print axioms Bolza.KYFiniteReplay.TrialLowerScore.polar_interval_swap
#print axioms Bolza.KYFiniteReplay.TrialLowerScore.matrix_swap
