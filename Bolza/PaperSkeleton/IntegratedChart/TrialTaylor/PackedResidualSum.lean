/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PackedResidual

/-! Evaluate a stored trial accumulator sum before checking its residuals
and error budget. The sum is the one in the ordered physical row run. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PackedResidualSum

open LengthTaylor
open Compare (Dat4)

private def addRow : List Mo → List Mo → (List Mo → Bool) → Bool
  | p :: ps, q :: qs, k => fM (p.add q) fun r => addRow ps qs fun rs => k (r :: rs)
  | _, _, k => k []

private def addRows : List (List Mo) → List (List Mo) → (List (List Mo) → Bool) → Bool
  | p :: ps, q :: qs, k => addRow p q fun r => addRows ps qs fun rs => k (r :: rs)
  | _, _, k => k []

/-- Evaluate each partial sum before applying the final check. -/
private def sumRows : List Ac → (Ac → Bool) → Bool
  | [], k => k ac0
  | a :: as, k => sumRows as fun s =>
    addRows a.P s.P fun P =>
    addRows a.Q s.Q fun Q =>
    addRow a.h s.h fun h =>
    fN (a.U + s.U) fun U => k ⟨P, Q, h, U⟩

private theorem addRow_eq (ps qs : List Mo) (k : List Mo → Bool) :
    addRow ps qs k = k (adL ps qs) := by
  induction ps generalizing qs k with
  | nil => rfl
  | cons p ps ih =>
    cases qs with
    | nil => rfl
    | cons q qs => rw [addRow, fM_eq, ih] <;> rfl

private theorem addRows_eq (ps qs : List (List Mo)) (k : List (List Mo) → Bool) :
    addRows ps qs k = k (adLL ps qs) := by
  induction ps generalizing qs k with
  | nil => rfl
  | cons p ps ih =>
    cases qs with
    | nil => rfl
    | cons q qs => rw [addRows, addRow_eq, ih] <;> rfl

private theorem sumRows_eq (as : List Ac) (k : Ac → Bool) :
    sumRows as k = k (sumAc as) := by
  induction as generalizing k with
  | nil => rfl
  | cons a as ih => rw [sumRows, ih, addRows_eq, addRows_eq, addRow_eq, fN_eq] <;> rfl

/-- Check the residual entries and the total error budget with one sum. -/
def checkRows (D : Dat4) (rows : List Ac) : Bool :=
  sumRows rows fun a => PackedResidual.checkEntries D a && decide (a.U ≤ D.u)

theorem checkRows_sound {D : Dat4} {rows : List Ac} (h : checkRows D rows = true) :
    PackedResidual.checkEntries D (sumAc rows) = true ∧ (sumAc rows).U ≤ D.u := by
  unfold checkRows at h
  rw [sumRows_eq] at h
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using h

end Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PackedResidualSum

#print axioms Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PackedResidualSum.checkRows_sound
