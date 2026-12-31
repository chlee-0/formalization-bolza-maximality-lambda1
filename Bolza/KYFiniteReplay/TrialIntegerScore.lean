/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialIntegerPhaseWeights
import Bolza.KYFiniteReplay.TrialPhaseMatrix
import Bolza.S33PsiFastEvaluatorMaterialize

/-! Combine the seven dot products of the trial evaluator into the real score. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialIntegerScore

open Analytic (Basis)
open Basic (Trial)
open TrialIntegerInterval (Interval dot dotUpper dot_eq dot_le_upper)
open TrialPhaseMatrix (column cosineSlot score)
open S33PsiFastEvaluatorMaterialize (forFin forFin_eq)
open scoped BigOperators

private abbrev Entries := List (Basis × Basis)

private def constants : Entries :=
  [(.inl 0, .inl 0), (.inl 1, .inl 0), (.inl 1, .inl 1)]

private def cuff (i : Fin 3) : Entries :=
  [(.inl (cosineSlot i), .inl 0), (.inl (cosineSlot i), .inl 1),
    (.inl (cosineSlot i), .inl (cosineSlot i)), (.inr i, .inr i)]

private def cross (i j : Fin 3) : Entries :=
  [(.inl (cosineSlot j), .inl (cosineSlot i)), (.inr j, .inr i)]

private def entries {α : Type*} (M : Basis → Basis → α) (es : Entries) : List α :=
  es.map fun (i, j) => M i j

private def sumGroups {α : Type*} [Add α] (c : α) (a : Fin 3 → α) (p01 p02 p12 : α) : α :=
  c + a 0 + a 1 + a 2 + p01 + p02 + p12

private def oneWeight (z : Trial) (p : Interval × Interval) (i : Fin 3) : List Interval :=
  TrialIntegerPhaseWeights.one (z 0) (z 1) (z (cosineSlot i)) p

private def pairWeight (z : Trial) (p q : Interval × Interval) (i j : Fin 3) : List Interval :=
  TrialIntegerPhaseWeights.two (z (cosineSlot i)) (z (cosineSlot j)) p q

/-- Upper endpoint of the quadratic score, in units of `2^-87`. -/
def upper (M : Basis → Basis → Interval) (z : Trial) (p : Fin 3 → Interval × Interval) : ℤ :=
  sumGroups (dotUpper (entries M constants) (TrialIntegerPhaseWeights.constant (z 0) (z 1)))
    (fun i => dotUpper (entries M (cuff i)) (oneWeight z (p i) i))
    (dotUpper (entries M (cross 0 1)) (pairWeight z (p 0) (p 1) 0 1))
    (dotUpper (entries M (cross 0 2)) (pairWeight z (p 0) (p 2) 0 2))
    (dotUpper (entries M (cross 1 2)) (pairWeight z (p 1) (p 2) 1 2))

private noncomputable def realDot (x y : List ℝ) : ℝ :=
  ((x.zip y).map fun p => p.1 * p.2).sum

private theorem realDot_scale (x y : List ℝ) (a b : ℝ) :
    realDot (x.map fun r => a * r) (y.map fun r => b * r) = (a * b) * realDot x y := by
  induction x generalizing y with
  | nil => simp [realDot]
  | cons x xs ih =>
    cases y with
    | nil => simp [realDot]
    | cons y ys =>
      change (a * x) * (b * y) + realDot (xs.map fun r => a * r) (ys.map fun r => b * r) =
        (a * b) * (x * y + realDot xs ys)
      rw [ih]
      ring

private theorem group_upper {M : Basis → Basis → Interval} {A : Basis → Basis → ℝ}
    (hM : ∀ i j, (M i j).Contains ((2 : ℝ) ^ (25 : ℕ) * A i j))
    (es : Entries) {w : List Interval} {ws : List ℝ}
    (hw : List.Forall₂ Interval.Contains w (ws.map fun r => (2 : ℝ) ^ (62 : ℕ) * r)) :
    (2 : ℝ) ^ (87 : ℕ) * realDot (entries A es) ws ≤ (dotUpper (entries M es) w : ℝ) := by
  have hA : List.Forall₂ Interval.Contains (entries M es)
      ((entries A es).map fun r => (2 : ℝ) ^ (25 : ℕ) * r) := by
    induction es with
    | nil => exact .nil
    | cons e es ih => exact .cons (hM e.1 e.2) ih
  have h : realDot ((entries A es).map fun r => (2 : ℝ) ^ (25 : ℕ) * r)
      (ws.map fun r => (2 : ℝ) ^ (62 : ℕ) * r) ≤ (dotUpper (entries M es) w : ℝ) :=
    dot_le_upper hA hw
  rw [realDot_scale, ← pow_add] at h
  exact h

private noncomputable def constantValues (z : Trial) : List ℝ :=
  [(z 0 : ℝ) ^ 2, 2 * (z 0 : ℝ) * (z 1 : ℝ), (z 1 : ℝ) ^ 2]

private noncomputable def oneValues (z : Trial) (q : Fin 3 → ℝ × ℝ) (i : Fin 3) : List ℝ :=
  let zc := (z (cosineSlot i) : ℝ)
  [2 * (z 0 : ℝ) * ((q i).1 * zc), 2 * (z 1 : ℝ) * ((q i).1 * zc),
    ((q i).1 * zc) ^ 2, (4 * (q i).2 * zc) ^ 2]

private noncomputable def pairValues (z : Trial) (q : Fin 3 → ℝ × ℝ) (i j : Fin 3) : List ℝ :=
  let zc := (z (cosineSlot i) : ℝ)
  let zd := (z (cosineSlot j) : ℝ)
  [2 * ((q i).1 * zc) * ((q j).1 * zd),
    2 * (4 * (q i).2 * zc) * (4 * (q j).2 * zd)]

private noncomputable def lowerEntry {n : ℕ} (A : Basis → Basis → ℝ)
    (side : Fin n → Basis) (i j : Fin n) : ℝ :=
  if i < j then A (side j) (side i) else A (side i) (side j)

private theorem regroup {A : Basis → Basis → ℝ} (hSymm : ∀ i j, A i j = A j i)
    (hEO : ∀ i j, A (.inl i) (.inr j) = 0) (hOE : ∀ i j, A (.inr i) (.inl j) = 0)
    (z : Trial) (q : Fin 3 → ℝ × ℝ) :
    score A z q = sumGroups (realDot (entries A constants) (constantValues z))
      (fun i => realDot (entries A (cuff i)) (oneValues z q i))
      (realDot (entries A (cross 0 1)) (pairValues z q 0 1))
      (realDot (entries A (cross 0 2)) (pairValues z q 0 2))
      (realDot (entries A (cross 1 2)) (pairValues z q 1 2)) := by
  have hLower {n : ℕ} (side : Fin n → Basis) (i j : Fin n) :
      A (side i) (side j) = lowerEntry A side i j := by
    by_cases h : i < j
    · simpa only [lowerEntry, if_pos h] using hSymm (side i) (side j)
    · simp only [lowerEntry, if_neg h]
  conv_lhs =>
    simp only [score, TrialPhaseMatrix.bilinear, Fintype.sum_sum_type, hEO, hOE, mul_zero,
      zero_mul, Finset.sum_const_zero, zero_add, add_zero]
    simp only [hLower (Sum.inl : Fin 5 → Basis), hLower (Sum.inr : Fin 3 → Basis)]
  norm_num [Fin.sum_univ_succ, lowerEntry, column, cosineSlot, sumGroups, realDot,
    entries, constants, cuff, cross, constantValues, oneValues, pairValues] <;> ring

theorem score_le_upper {M : Basis → Basis → Interval} {A : Basis → Basis → ℝ}
    (hM : ∀ i j, (M i j).Contains ((2 : ℝ) ^ (25 : ℕ) * A i j))
    (hSymm : ∀ i j, A i j = A j i) (hEO : ∀ i j, A (.inl i) (.inr j) = 0)
    (hOE : ∀ i j, A (.inr i) (.inl j) = 0)
    (z : Trial) {p : Fin 3 → Interval × Interval} {q : Fin 3 → ℝ × ℝ}
    (hQ : ∀ i, (p i).1.Contains ((2 : ℝ) ^ (31 : ℕ) * (q i).1) ∧
      (p i).2.Contains ((2 : ℝ) ^ (31 : ℕ) * (q i).2)) :
    (2 : ℝ) ^ (87 : ℕ) * score A z q ≤ (upper M z p : ℝ) := by
  have h0 : (2 : ℝ) ^ (87 : ℕ) * realDot (entries A constants) (constantValues z) ≤
      (dotUpper (entries M constants) (TrialIntegerPhaseWeights.constant (z 0) (z 1)) : ℝ) :=
    group_upper hM constants (by simpa [constantValues] using
      TrialIntegerPhaseWeights.constant_contains (z 0) (z 1))
  have h1 (i : Fin 3) :
      (2 : ℝ) ^ (87 : ℕ) * realDot (entries A (cuff i)) (oneValues z q i) ≤
        (dotUpper (entries M (cuff i)) (oneWeight z (p i) i) : ℝ) :=
    group_upper hM (cuff i) (by simpa [oneValues, oneWeight] using
      TrialIntegerPhaseWeights.one_contains (z 0) (z 1) (z (cosineSlot i)) (hQ i).1 (hQ i).2)
  have h2 (i j : Fin 3) :
      (2 : ℝ) ^ (87 : ℕ) * realDot (entries A (cross i j)) (pairValues z q i j) ≤
        (dotUpper (entries M (cross i j)) (pairWeight z (p i) (p j) i j) : ℝ) := by
    have hW := TrialIntegerPhaseWeights.two_contains (z (cosineSlot i)) (z (cosineSlot j))
      (hQ i).1 (hQ i).2 (hQ j).1 (hQ j).2
    exact group_upper hM (cross i j) (by simpa [pairValues, pairWeight] using hW)
  rw [regroup hSymm hEO hOE]
  simp only [upper, sumGroups, Int.cast_add, mul_add]
  have hCuffs := add_le_add (add_le_add (add_le_add h0 (h1 0)) (h1 1)) (h1 2)
  exact add_le_add (add_le_add (add_le_add hCuffs (h2 0 1)) (h2 0 2)) (h2 1 2)

private def withDots (m : List Interval) (w : Fin 3 → List Interval) (k : (Fin 3 → ℤ) → Bool) :
    Bool :=
  forFin 3 (fun j next => dot m (w j) 0 next) k

private theorem withDots_eq (m : List Interval) (w : Fin 3 → List Interval)
    (k : (Fin 3 → ℤ) → Bool) :
    withDots m w k = k (fun j => dotUpper m (w j)) :=
  forFin_eq 3 _ _ (fun j next => by simp only [dot_eq, zero_add]) k

private def withPairs (m : List Interval) (w : Fin 3 → Fin 3 → List Interval)
    (k : (Fin 3 → Fin 3 → ℤ) → Bool) : Bool :=
  forFin 3 (fun i next => withDots m (w i) next) k

private theorem withPairs_eq (m : List Interval) (w : Fin 3 → Fin 3 → List Interval)
    (k : (Fin 3 → Fin 3 → ℤ) → Bool) :
    withPairs m w k = k (fun i j => dotUpper m (w i j)) :=
  forFin_eq 3 _ _ (fun i next => withDots_eq m (w i) next) k

/-- Evaluate each grouped dot once, then check all 27 combinations. -/
def check (M : Basis → Basis → Interval) (z : Trial) (p : Fin 3 → Fin 3 → Interval × Interval)
    (bound : ℤ) : Bool :=
  dot (entries M constants) (TrialIntegerPhaseWeights.constant (z 0) (z 1)) 0 fun c =>
  withDots (entries M (cuff 0)) (fun j => oneWeight z (p 0 j) 0) fun a0 =>
  withDots (entries M (cuff 1)) (fun j => oneWeight z (p 1 j) 1) fun a1 =>
  withDots (entries M (cuff 2)) (fun j => oneWeight z (p 2 j) 2) fun a2 =>
  withPairs (entries M (cross 0 1)) (fun i j => pairWeight z (p 0 i) (p 1 j) 0 1) fun p01 =>
  withPairs (entries M (cross 0 2)) (fun i j => pairWeight z (p 0 i) (p 2 j) 0 2) fun p02 =>
  withPairs (entries M (cross 1 2)) (fun i j => pairWeight z (p 1 i) (p 2 j) 1 2) fun p12 =>
  decide (∀ pick : Fin 3 → Fin 3,
    c + a0 (pick 0) + a1 (pick 1) + a2 (pick 2) + p01 (pick 0) (pick 1) +
      p02 (pick 0) (pick 2) + p12 (pick 1) (pick 2) ≤ bound)

theorem upper_le_of_check {M : Basis → Basis → Interval} {z : Trial}
    {p : Fin 3 → Fin 3 → Interval × Interval} {bound : ℤ}
    (h : check M z p bound = true) (pick : Fin 3 → Fin 3) :
    upper M z (fun i => p i (pick i)) ≤ bound := by
  simp only [check, dot_eq, zero_add, withDots_eq, withPairs_eq, decide_eq_true_eq] at h
  exact h pick

theorem score_le_of_check {M : Basis → Basis → Interval} {A : Basis → Basis → ℝ}
    (hM : ∀ i j, (M i j).Contains ((2 : ℝ) ^ (25 : ℕ) * A i j))
    (hSymm : ∀ i j, A i j = A j i) (hEO : ∀ i j, A (.inl i) (.inr j) = 0)
    (hOE : ∀ i j, A (.inr i) (.inl j) = 0)
    {z : Trial} {p : Fin 3 → Fin 3 → Interval × Interval} {q : Fin 3 → Fin 3 → ℝ × ℝ}
    (hQ : ∀ i j, (p i j).1.Contains ((2 : ℝ) ^ (31 : ℕ) * (q i j).1) ∧
      (p i j).2.Contains ((2 : ℝ) ^ (31 : ℕ) * (q i j).2))
    {bound : ℤ} (hCheck : check M z p bound = true) (pick : Fin 3 → Fin 3) :
    score A z (fun i => q i (pick i)) ≤ (bound : ℝ) / 2 ^ (87 : ℕ) := by
  apply (le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ (87 : ℕ))).2
  rw [mul_comm]
  exact (score_le_upper hM hSymm hEO hOE z (fun i => hQ i (pick i))).trans
    (by exact_mod_cast upper_le_of_check hCheck pick)

end Bolza.KYFiniteReplay.TrialIntegerScore

#print axioms Bolza.KYFiniteReplay.TrialIntegerScore.score_le_upper
#print axioms Bolza.KYFiniteReplay.TrialIntegerScore.upper_le_of_check
#print axioms Bolza.KYFiniteReplay.TrialIntegerScore.score_le_of_check
