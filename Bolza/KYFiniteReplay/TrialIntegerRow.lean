/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialIntegerInterval

/-! Midpoint-radius conversion and the polarized row accumulator from
the trial evaluator. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialIntegerRow

open TrialIntegerInterval (Interval add scale contains_add contains_scale)
open S33PsiFastEvaluatorMaterialize (withNat withInt withNat_eq withInt_eq)

/-- Integer endpoints on one grid give an exact midpoint and radius on the
grid with twice the resolution. -/
def ofBounds (lo hi : ℤ) : Interval := (lo + hi, (hi - lo).toNat)

theorem ofBounds_contains_iff {lo hi : ℤ} (h : lo ≤ hi) (x : ℝ) :
    (ofBounds lo hi).Contains (2 * x) ↔ (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ) := by
  have hRadiusInt : (((hi - lo).toNat : ℕ) : ℤ) = hi - lo :=
    Int.toNat_of_nonneg (sub_nonneg.mpr h)
  have hRadius : (((hi - lo).toNat : ℕ) : ℝ) = (hi : ℝ) - (lo : ℝ) := by
    exact_mod_cast hRadiusInt
  change |2 * x - ((lo + hi : ℤ) : ℝ)| ≤ (((hi - lo).toNat : ℕ) : ℝ) ↔ _
  rw [Int.cast_add, hRadius, abs_le]
  constructor
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hl, hu⟩
    exact ⟨by linarith, by linarith⟩

/-- Accumulate the row in integer units and evaluate each new midpoint and
radius before using them in the next term. -/
def row : List ℤ → List Interval → Interval → (Interval → Bool) → Bool
  | n :: ns, p :: ps, a, k =>
    withInt (a.1 + n * p.1) fun m =>
      withNat (a.2 + n.natAbs * p.2) fun e =>
        row ns ps (m, e) k
  | _, _, a, k => k a

def rowSum : List ℤ → List Interval → Interval
  | n :: ns, p :: ps => add (scale n p) (rowSum ns ps)
  | _, _ => (0, 0)

theorem row_eq (ns : List ℤ) (ps : List Interval) (a : Interval) (k : Interval → Bool) :
    row ns ps a k = k (add a (rowSum ns ps)) := by
  induction ns generalizing ps a with
  | nil => simp [row, rowSum, add]
  | cons n ns ih =>
    cases ps with
    | nil => simp [row, rowSum, add]
    | cons p ps =>
      simp [row, rowSum, ih, withInt_eq, withNat_eq, add, scale, add_assoc]

theorem contains_rowSum {ps : List Interval} {xs : List ℝ}
    (h : List.Forall₂ Interval.Contains ps xs) (ns : List ℤ) :
    (rowSum ns ps).Contains (((ns.zip xs).map fun q => (q.1 : ℝ) * q.2).sum) := by
  induction h generalizing ns with
  | nil => cases ns <;> simp [rowSum, Interval.Contains]
  | @cons p x ps xs hx _ ih =>
    cases ns with
    | nil => simp [rowSum, Interval.Contains]
    | cons n ns =>
      simpa only [rowSum, List.zip_cons_cons, List.map_cons, List.sum_cons]
        using contains_add (contains_scale n hx) (ih ns)

end Bolza.KYFiniteReplay.TrialIntegerRow

#print axioms Bolza.KYFiniteReplay.TrialIntegerRow.ofBounds_contains_iff
#print axioms Bolza.KYFiniteReplay.TrialIntegerRow.row_eq
#print axioms Bolza.KYFiniteReplay.TrialIntegerRow.contains_rowSum
