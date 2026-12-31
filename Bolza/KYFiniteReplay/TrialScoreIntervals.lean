/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialEntryIntervals
import Bolza.KYFiniteReplay.TrialReplay

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialScoreIntervals

open Analytic (Basis Block Coefficients lowerEntry)
open Basic (Cell Trial)
open LengthPolarization (polarEval)
open TrialPhaseMatrix (bilinear cosineSlot score)
open S33PsiIntervalArithmetic (Interval)
open scoped BigOperators

private def point (x : ℚ) : Interval := ⟨x, x⟩

private theorem point_contains (x : ℚ) : (point x).Contains (x : ℝ) := ⟨le_rfl, le_rfl⟩

/-- Reflected odd slots retain the factor four of the unshifted column. -/
def column (p : Fin 3 → Interval × Interval) (z : Trial) : Basis → Interval
  | .inl j => if j.val < 2 then point (z j)
      else (p ⟨j.val - 2, by have hj := j.isLt; omega⟩).1.mul (point (z j))
  | .inr i => (p i).2.mul (point (4 * (z (cosineSlot i) : ℚ)))

theorem column_contains {p : Fin 3 → Interval × Interval} {q : Fin 3 → ℝ × ℝ}
    (h : ∀ i, (p i).1.Contains (q i).1 ∧ (p i).2.Contains (q i).2) (z : Trial) (k : Basis) :
    (column p z k).Contains (TrialPhaseMatrix.column q z k) := by
  cases k with
  | inl j =>
    by_cases hj : j.val < 2
    · simpa only [column, TrialPhaseMatrix.column, if_pos hj, Rat.cast_intCast] using
        point_contains (z j)
    · simp only [column, TrialPhaseMatrix.column, if_neg hj]
      have hc := Interval.contains_mul (h ⟨j.val - 2, by have h := j.isLt; omega⟩).1
        (point_contains (z j))
      simpa only [Rat.cast_intCast] using hc
  | inr i =>
    have hc := Interval.contains_mul (h i).2 (point_contains (4 * (z (cosineSlot i) : ℚ)))
    simpa only [column, TrialPhaseMatrix.column, Rat.cast_mul, Rat.cast_ofNat,
      Rat.cast_intCast, mul_assoc, mul_left_comm] using hc

/-- Retain the sign in each term before summing its upper endpoint. -/
def upper (M : Basis → Basis → Interval) (y : Basis → Interval) : ℚ :=
  ∑ i, ∑ j, (((y i).mul (M i j)).mul (y j)).hi

theorem bilinear_le_upper {M : Basis → Basis → Interval} {y : Basis → Interval}
    {A : Basis → Basis → ℝ} {v : Basis → ℝ}
    (hM : ∀ i j, (M i j).Contains (A i j)) (hy : ∀ i, (y i).Contains (v i)) :
    bilinear A v v ≤ (upper M y : ℝ) := by
  simp only [bilinear, upper, Rat.cast_sum]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
    (Interval.contains_mul (Interval.contains_mul (hy i) (hM i j)) (hy j)).2

theorem matrix_contains {B : Block} {a : Coefficients} {β : Basic.Interval} {βR : ℝ}
    (ha : a.enclosed B) (hβ : β.contains βR) (v w : Fin 3 → ℚ) (i j : Basis) :
    (TrialEntryIntervals.matrix B β v w i j).Contains
      (TrialPolarMatrix.centered a (fun k => (v k : ℝ)) (fun k => (w k : ℝ)) βR i j) := by
  cases i with
  | inl i =>
    cases j with
    | inl j =>
      change Interval.Contains _ (polarEval (a.P (.inl (lowerEntry i j))) _ _ +
        βR * polarEval (a.H i) _ _ * polarEval (a.H j) _ _)
      simpa only [mul_assoc] using TrialEntryIntervals.contains_even ha hβ v w i j
    | inr j =>
      rw [TrialPolarMatrix.even_odd]
      norm_num [TrialEntryIntervals.matrix, Interval.Contains]
  | inr i =>
    cases j with
    | inl j =>
      rw [TrialPolarMatrix.odd_even]
      norm_num [TrialEntryIntervals.matrix, Interval.Contains]
    | inr j =>
      change Interval.Contains _ (polarEval (a.P (.inr (lowerEntry i j))) _ _ + βR * 0 * 0)
      simpa only [mul_zero, add_zero] using TrialEntryIntervals.contains_odd β ha v w i j

/-- Rational checks on the diagonal and on the phase choices discharge
the vertex hypotheses of the trial leaf. -/
theorem vertex_bounds {Q : Cell} {B : Block} {a : Coefficients}
    {β : Basic.Interval} {βR : ℝ} (ha : a.enclosed B) (hβ : β.contains βR)
    (v w : Fin 3 → ℚ) (z : Trial) (boxes : Fin 3 → Fin 3 → Interval × Interval)
    (hBoxes : ∀ i j,
      let q := PhaseTriangle.vertex (Real.pi * (Q.twists i).lo) (Real.pi * (Q.twists i).hi) j
      (boxes i j).1.Contains q.1 ∧ (boxes i j).2.Contains q.2)
    (hCos : ∀ i, 0 ≤ (TrialEntryIntervals.matrix B β v w (.inl (cosineSlot i)) (.inl (cosineSlot i))).lo)
    (hSin : ∀ i, 0 ≤ (TrialEntryIntervals.matrix B β v w (.inr i) (.inr i)).lo)
    {bound : ℚ} (hUpper : ∀ pick : Fin 3 → Fin 3,
      upper (TrialEntryIntervals.matrix B β v w) (column (fun i => boxes i (pick i)) z) ≤ bound) :
    TrialReplay.VertexBounds Q z
      (TrialPolarMatrix.centered a (fun k => (v k : ℝ)) (fun k => (w k : ℝ)) βR) (bound : ℝ) := by
  have hM := matrix_contains ha hβ v w
  refine ⟨fun i => (Rat.cast_nonneg.mpr (hCos i)).trans (hM _ _).1,
    fun i => (Rat.cast_nonneg.mpr (hSin i)).trans (hM _ _).1, ?_⟩
  intro pick
  exact (bilinear_le_upper hM (column_contains (fun i => hBoxes i (pick i)) z)).trans
    (Rat.cast_le.mpr (hUpper pick))

end Bolza.KYFiniteReplay.TrialScoreIntervals

#print axioms Bolza.KYFiniteReplay.TrialScoreIntervals.column_contains
#print axioms Bolza.KYFiniteReplay.TrialScoreIntervals.bilinear_le_upper
#print axioms Bolza.KYFiniteReplay.TrialScoreIntervals.vertex_bounds
