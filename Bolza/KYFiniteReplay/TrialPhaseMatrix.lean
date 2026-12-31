/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Analytic
import Bolza.KYFiniteReplay.PhaseReduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialPhaseMatrix

open Analytic (Basis trialColumn)
open Basic (Trial)
open PaperSkeleton.Theta (Triple)
open scoped BigOperators

/-- The three cosine slots follow the two constant slots. -/
def cosineSlot (i : Fin 3) : Fin 5 := ⟨i.val + 2, by have hi := i.isLt; omega⟩

/-- Evaluate the unshifted trial column at a chosen phase in each cuff. -/
def column (q : Fin 3 → ℝ × ℝ) (z : Trial) : Basis → ℝ
  | .inl j => if j.val < 2 then (z j : ℝ)
      else (q ⟨j.val - 2, by have hj := j.isLt; omega⟩).1 * (z j : ℝ)
  | .inr i => 4 * (q i).2 * (z (cosineSlot i) : ℝ)

theorem column_at_twist (u : Triple) (z : Trial) :
    column (fun i => (Real.cos (Real.pi * u i), Real.sin (Real.pi * u i))) z = trialColumn u z := by
  funext i
  cases i with
  | inl j => rfl
  | inr j => rfl

def bilinear (M : Basis → Basis → ℝ) (x y : Basis → ℝ) : ℝ :=
  ∑ i, ∑ j, x i * M i j * y j

def score (M : Basis → Basis → ℝ) (z : Trial) (q : Fin 3 → ℝ × ℝ) : ℝ :=
  bilinear M (column q z) (column q z)

private def unit (i : Basis) (j : Basis) : ℝ := if j = i then 1 else 0

private theorem column_update (q : Fin 3 → ℝ × ℝ) (z : Trial) (i : Fin 3) (r : ℝ × ℝ) :
    column (Function.update q i r) z = fun k =>
      column (Function.update q i (0, 0)) z k +
        (r.1 * (z (cosineSlot i) : ℝ)) * unit (.inl (cosineSlot i)) k +
        (4 * r.2 * (z (cosineSlot i) : ℝ)) * unit (.inr i) k := by
  funext k
  cases k with
  | inl j =>
    fin_cases i <;> fin_cases j <;>
      norm_num [column, cosineSlot, unit, Function.update_apply]
  | inr j =>
    fin_cases i <;> fin_cases j <;>
      norm_num [column, cosineSlot, unit, Function.update_apply]

private theorem bilinear_unit (M : Basis → Basis → ℝ) (i j : Basis) :
    bilinear M (unit i) (unit j) = M i j := by
  simp only [bilinear, unit, ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

private theorem bilinear_expand (M : Basis → Basis → ℝ) (e c s : Basis → ℝ) (x y : ℝ) :
    bilinear M (fun i => e i + x * c i + y * s i) (fun i => e i + x * c i + y * s i) =
      x ^ 2 * bilinear M c c + y ^ 2 * bilinear M s s +
      x * (bilinear M e c + bilinear M c e) + y * (bilinear M e s + bilinear M s e) +
      bilinear M e e + x * y * (bilinear M c s + bilinear M s c) := by
  simp only [bilinear, mul_add, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- Positivity of the six phase diagonals and parity give the exact
separate quadratic form consumed by the 27-vertex reduction. -/
theorem score_form (M : Basis → Basis → ℝ) (z : Trial)
    (hEvenOdd : ∀ i j, M (.inl i) (.inr j) = 0)
    (hOddEven : ∀ i j, M (.inr i) (.inl j) = 0)
    (hCos : ∀ i, 0 ≤ M (.inl (cosineSlot i)) (.inl (cosineSlot i)))
    (hSin : ∀ i, 0 ≤ M (.inr i) (.inr i)) (q : Fin 3 → ℝ × ℝ) (i : Fin 3) :
    ∃ A B L N C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ r, score M z (Function.update q i r) = PhaseConvexity.value A B L N C r := by
  let e := column (Function.update q i (0, 0)) z
  let c := unit (.inl (cosineSlot i))
  let s := unit (.inr i)
  let zc : ℝ := z (cosineSlot i)
  refine ⟨zc ^ 2 * M (.inl (cosineSlot i)) (.inl (cosineSlot i)),
    (4 * zc) ^ 2 * M (.inr i) (.inr i),
    zc * (bilinear M e c + bilinear M c e), 4 * zc * (bilinear M e s + bilinear M s e),
    bilinear M e e, mul_nonneg (sq_nonneg _) (hCos i), mul_nonneg (sq_nonneg _) (hSin i), ?_⟩
  intro r
  unfold score PhaseConvexity.value
  rw [column_update]
  change bilinear M (fun k => e k + (r.1 * zc) * c k + (4 * r.2 * zc) * s k)
    (fun k => e k + (r.1 * zc) * c k + (4 * r.2 * zc) * s k) = _
  rw [bilinear_expand]
  simp only [c, s, bilinear_unit, hEvenOdd, hOddEven, add_zero, mul_zero]
  ring

theorem score_le_of_vertices (M : Basis → Basis → ℝ) (z : Trial)
    (hEvenOdd : ∀ i j, M (.inl i) (.inr j) = 0)
    (hOddEven : ∀ i j, M (.inr i) (.inl j) = 0)
    (hCos : ∀ i, 0 ≤ M (.inl (cosineSlot i)) (.inl (cosineSlot i)))
    (hSin : ∀ i, 0 ≤ M (.inr i) (.inr i))
    (a b u : Triple) (ha : ∀ i, a i ≤ u i) (hb : ∀ i, u i ≤ b i)
    (hWidth : ∀ i, b i - a i ≤ 1 / 2) {upper : ℝ}
    (hBound : ∀ pick : Fin 3 → Fin 3,
      score M z (fun i => PhaseTriangle.vertex (Real.pi * a i) (Real.pi * b i) (pick i)) ≤ upper) :
    bilinear M (trialColumn u z) (trialColumn u z) ≤ upper := by
  have h := PhaseReduction.score_le_of_vertices (score M z) a b u ha hb hWidth
    (score_form M z hEvenOdd hOddEven hCos hSin) hBound
  unfold score at h
  rwa [column_at_twist] at h

end Bolza.KYFiniteReplay.TrialPhaseMatrix

#print axioms Bolza.KYFiniteReplay.TrialPhaseMatrix.column_at_twist
#print axioms Bolza.KYFiniteReplay.TrialPhaseMatrix.score_form
#print axioms Bolza.KYFiniteReplay.TrialPhaseMatrix.score_le_of_vertices
