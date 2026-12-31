/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TrialRows
import Batteries.Tactic.OpenPrivate

/-! The marked trial: the cuff trials in the theta frame.
The native first hexagon is the left copy of the labelled hexagon. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareValue

open PaperSkeleton.Theta (Triple)
open KYFiniteReplay.Basic (Trial)
open KYFiniteReplay.Analytic (trialColumn)
open TrialRows (basisJet)
open LengthMap (Frame)
open scoped BigOperators

open private φ extension_at_cuff from Bolza.PaperSkeleton.IntegratedChart.TrialRows

/-- The signed arclength is positive on the native left half-cuff. -/
def sheetSign (b : Bool) : ℝ := if b then -1 else 1

private def modeIndex (i : Fin 3) : Fin 5 := ⟨i.val + 2, by omega⟩

/-- The actual integer trial column on either ruled hexagon. -/
def value (u : Triple) (z : Trial) (b : Bool) (s : TrialRows.Piece) (x : TrialRows.Plane) : ℝ :=
  (∑ i : Fin 5, trialColumn u z (.inl i) * (basisJet s x (.inl i)).1) +
    sheetSign b * ∑ i : Fin 3, trialColumn u z (.inr i) * (basisJet s x (.inr i)).1

/-- The trapezoids and triangle in the order used by the native length map. -/
def atSquare (u : Triple) (z : Trial) (b : Bool) : Frame.Squares → ℝ
  | .inl (i, r, v) => value u z b (some i) (r, v)
  | .inr (r, v) => value u z b none (r, v)

/-- The constant part of the trace, from the two constant differences. -/
def constantTrace (z : Trial) (j : Fin 3) : ℝ :=
  let d (i : Fin 3) : ℝ := if i = j then 1 else 0
  (z 0 : ℝ) * (1 / 2 * (d 1 - d 2)) +
    (z 1 : ℝ) * (1 / 4 * (2 * d 0 - d 1 - d 2))

/-- The first-harmonic amplitude on cuff `j`. -/
def amplitude (z : Trial) (j : Fin 3) : ℝ := z (modeIndex j)

private theorem phi_cuff (i j : Fin 3) (r : ℝ) :
    (φ i (some j) (r, 0)).1 = if i = j then 1 else 0 :=
  extension_at_cuff _ _ _ j r

private theorem even_cuff_term (u : Triple) (z : Trial) (i j : Fin 3) (r : ℝ) :
    trialColumn u z (.inl (modeIndex i)) *
        (basisJet (some j) (r, 0) (.inl (modeIndex i))).1 =
      if i = j then Real.cos (Real.pi * u i) * amplitude z i * Real.cos (Real.pi * r)
      else 0 := by
  have hi : ¬ (modeIndex i).val < 2 := by simp [modeIndex]
  simp only [trialColumn, basisJet, if_neg hi, dif_neg hi]
  have he : (⟨(modeIndex i).val - 2, by have h := (modeIndex i).isLt; omega⟩ : Fin 3) = i :=
    Fin.ext (by simp [modeIndex])
  rw [he, TrialRows.evenMode_at_cuff]
  by_cases h : i = j <;> simp [h, amplitude]

private theorem odd_cuff_term (u : Triple) (z : Trial) (i j : Fin 3) (r : ℝ) :
    trialColumn u z (.inr i) * (basisJet (some j) (r, 0) (.inr i)).1 =
      if i = j then Real.sin (Real.pi * u i) * amplitude z i * Real.sin (Real.pi * r)
      else 0 := by
  simp only [trialColumn, basisJet, Prod.smul_fst, smul_eq_mul, TrialRows.oddMode_at_cuff]
  change (4 * Real.sin (Real.pi * u i) * amplitude z i) *
    (1 / 4 * (if i = j then Real.sin (Real.pi * r) else 0)) = _
  split <;> ring

private theorem even_cuff_sum (u : Triple) (z : Trial) (j : Fin 3) (r : ℝ) :
    (∑ i : Fin 5, trialColumn u z (.inl i) * (basisJet (some j) (r, 0) (.inl i)).1) =
      constantTrace z j + Real.cos (Real.pi * u j) * amplitude z j * Real.cos (Real.pi * r) := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  change (z 0 : ℝ) * ((1 / 2 : ℝ) • (φ 1 (some j) (r, 0) - φ 2 (some j) (r, 0))).1 +
      ((z 1 : ℝ) * ((1 / 4 : ℝ) • ((2 : ℝ) • φ 0 (some j) (r, 0) -
        φ 1 (some j) (r, 0) - φ 2 (some j) (r, 0))).1 +
      ∑ i : Fin 3, trialColumn u z (.inl (modeIndex i)) *
        (basisJet (some j) (r, 0) (.inl (modeIndex i))).1) = _
  simp only [Prod.smul_fst, Prod.fst_sub, smul_eq_mul, phi_cuff, even_cuff_term, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, constantTrace]
  ring

/-- The trace of the exact row column is a constant plus the same first
harmonic on both half-cuffs, with the signed arclength in the argument. -/
theorem value_cuff (u : Triple) (z : Trial) (b : Bool) (j : Fin 3) (r : ℝ) :
    value u z b (some j) (r, 0) =
      constantTrace z j + amplitude z j * Real.cos (Real.pi * (sheetSign b * r - u j)) := by
  rw [value, even_cuff_sum]
  simp only [odd_cuff_term, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  cases b <;> simp only [sheetSign, Bool.false_eq_true, if_false, if_true, one_mul,
    neg_one_mul, mul_sub, Real.cos_sub, mul_neg, Real.cos_neg, Real.sin_neg] <;> ring

end Bolza.PaperSkeleton.IntegratedChart.TrialPhysical.SquareValue
