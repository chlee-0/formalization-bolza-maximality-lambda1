/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.TrialLowerScore
import Bolza.KYFiniteReplay.TrialScoreIntervals
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialLowerReplay

open Analytic (Basis Block Coefficients Tables)
open Basic (Bits Cell Problem Trial trialNormSq)
open LengthReplayBounds (corner normalized)
open Replay (Action InBlock)
open S33PsiIntervalArithmetic (Interval)
open TrialPhaseMatrix (cosineSlot)

def cornerIndex (b : Bits) : Nat :=
  (if b.bit 0 then 4 else 0) + (if b.bit 1 then 2 else 0) + (if b.bit 2 then 1 else 0)

/-- Round the evaluated entries. The supplied coefficient block is used at its exact precision. -/
def matrix (B : Block) (β : Basic.Interval) (v w : Fin 3 → ℚ) (i j : Basis) : Interval :=
  S33PsiPrecisionRounding.roundOut 24 (TrialEntryIntervals.matrix B β v w i j)

structure PairChecks (B : Block) (β : Basic.Interval) (v w : Fin 3 → ℚ) (z : Trial)
    (boxes : Fin 3 → Fin 3 → Interval × Interval) (upper : ℚ) : Prop where
  cosine_nonneg : ∀ i, 0 ≤ (matrix B β v w (.inl (cosineSlot i)) (.inl (cosineSlot i))).lo
  sine_nonneg : ∀ i, 0 ≤ (matrix B β v w (.inr i) (.inr i)).lo
  score_le : ∀ pick : Fin 3 → Fin 3, TrialLowerScore.upper (matrix B β v w)
    (TrialScoreIntervals.column (fun i => boxes i (pick i)) z) ≤ upper

private def phaseIndices : List (Fin 3) := [0, 1, 2]

private theorem mem_phaseIndices (i : Fin 3) : i ∈ phaseIndices := by
  fin_cases i <;> decide

/-- Check the six diagonal signs and all 27 phase choices against one matrix. -/
def checkMatrix (M : Basis → Basis → Interval) (z : Trial)
    (boxes : Fin 3 → Fin 3 → Interval × Interval) (upper : ℚ) : Bool :=
  (decide (∀ i, 0 ≤ (M (.inl (cosineSlot i)) (.inl (cosineSlot i))).lo) &&
    decide (∀ i, 0 ≤ (M (.inr i) (.inr i)).lo)) &&
    phaseIndices.all (fun i => phaseIndices.all (fun j => phaseIndices.all (fun k =>
      decide (TrialLowerScore.upper M (TrialScoreIntervals.column (fun n => boxes n (![i, j, k] n)) z) ≤ upper))))

/-- Check one leaf at one length pair. -/
def checkPair (B : Block) (β : Basic.Interval) (v w : Fin 3 → ℚ) (z : Trial)
    (boxes : Fin 3 → Fin 3 → Interval × Interval) (upper : ℚ) : Bool :=
  checkMatrix (matrix B β v w) z boxes upper

theorem pairChecks_of_check {B : Block} {β : Basic.Interval} {v w : Fin 3 → ℚ} {z : Trial}
    {boxes : Fin 3 → Fin 3 → Interval × Interval} {upper : ℚ}
    (hc : checkPair B β v w z boxes upper = true) : PairChecks B β v w z boxes upper := by
  simp only [checkPair, checkMatrix, Bool.and_eq_true, decide_eq_true_eq] at hc
  refine ⟨hc.1.1, hc.1.2, ?_⟩
  intro pick
  have h₀ := List.all_eq_true.mp hc.2 (pick 0) (mem_phaseIndices _)
  have h₁ := List.all_eq_true.mp h₀ (pick 1) (mem_phaseIndices _)
  have h₂ := of_decide_eq_true (List.all_eq_true.mp h₁ (pick 2) (mem_phaseIndices _))
  have he : (![pick 0, pick 1, pick 2] : Fin 3 → Fin 3) = pick := by
    funext i
    fin_cases i <;> rfl
  simpa only [he] using h₂

theorem vertex_bounds {Q : Cell} {B : Block} {a : Coefficients} {β : Basic.Interval} {βR : ℝ}
    (ha : a.enclosed B) (hβ : β.contains βR) (v w : Fin 3 → ℚ) (z : Trial)
    (boxes : Fin 3 → Fin 3 → Interval × Interval) {upper : ℚ}
    (hBoxes : ∀ i j,
      let q := PhaseTriangle.vertex (Real.pi * (Q.twists i).lo) (Real.pi * (Q.twists i).hi) j
      (boxes i j).1.Contains q.1 ∧ (boxes i j).2.Contains q.2)
    (h : PairChecks B β v w z boxes upper) :
    TrialReplay.VertexBounds Q z
      (TrialPolarMatrix.centered a (fun k => (v k : ℝ)) (fun k => (w k : ℝ)) βR) (upper : ℝ) := by
  have hM (i j : Basis) : (matrix B β v w i j).Contains
      (TrialPolarMatrix.centered a (fun k => (v k : ℝ)) (fun k => (w k : ℝ)) βR i j) :=
    S33PsiPrecisionRounding.contains_roundOut 24 (TrialScoreIntervals.matrix_contains ha hβ v w i j)
  refine ⟨fun i => (Rat.cast_nonneg.mpr (h.cosine_nonneg i)).trans (hM _ _).1,
    fun i => (Rat.cast_nonneg.mpr (h.sine_nonneg i)).trans (hM _ _).1, ?_⟩
  intro pick
  exact (TrialLowerScore.bilinear_le_upper
    (TrialPolarMatrix.centered_symmetric a _ _ βR)
    (TrialPolarMatrix.even_odd a _ _ βR) (TrialPolarMatrix.odd_even a _ _ βR)
    hM (TrialScoreIntervals.column_contains (fun i => hBoxes i (pick i)) z)).trans
      (Rat.cast_le.mpr (h.score_le pick))

/-- Each unordered pair of ordered length corners needs one checker call.
The trial leaf still uses the physical block enclosure at the given point. -/
theorem checked_trial {problem : Problem} {data : Tables} {Q : Cell}
    {slot column : Nat} {upper : ℚ} {B : Block} {z : Trial}
    (hUpper : upper < -1 / 10000) (hLookup : data.blocks[slot]? = some B)
    (hColumn : data.columns[column]? = some z) (hz : z ≠ 0) (hInBlock : InBlock Q B)
    (hWidth : 0 < Q.lengths.width) (hIndex : Monotone Q.lengths.index)
    (hArea : B.U.hi < data.scalars.pi.lo)
    (hTwists : ∀ i, (Q.twists i).hi - (Q.twists i).lo ≤ 1 / 2)
    (boxes : Fin 3 → Fin 3 → Interval × Interval)
    (hBoxes : ∀ i j,
      let q := PhaseTriangle.vertex (Real.pi * (Q.twists i).lo) (Real.pi * (Q.twists i).hi) j
      (boxes i j).1.Contains q.1 ∧ (boxes i j).2.Contains q.2)
    (hChecks : ∀ b c : Bits, Monotone (corner Q.lengths b) → Monotone (corner Q.lengths c) →
      cornerIndex b ≤ cornerIndex c →
      PairChecks B (TrialEntryIntervals.centering data.scalars.pi B.U.hi)
        (normalized B (corner Q.lengths b)) (normalized B (corner Q.lengths c)) z boxes
        (upper * ∑ i : Fin 5, (z i : ℚ) ^ 2)) :
    Action.checked problem data Q (.trial slot column upper) := by
  apply TrialReplay.checked_trial hUpper hLookup hColumn hz hInBlock hWidth hIndex hArea hTwists
  intro hScalars a ha b c hb hc
  have hβ : (TrialEntryIntervals.centering data.scalars.pi B.U.hi).contains
      (TrialReplay.centeringFactor (B.U.hi : ℝ)) :=
    TrialEntryIntervals.centering_contains hScalars.1 hArea
  have hFor (v w : Bits) (hv : Monotone (corner Q.lengths v)) (hw : Monotone (corner Q.lengths w))
      (hvw : cornerIndex v ≤ cornerIndex w) := vertex_bounds ha hβ
    (normalized B (corner Q.lengths v)) (normalized B (corner Q.lengths w)) z boxes hBoxes
    (hChecks v w hv hw hvw)
  have hSymm : TrialPolarMatrix.centered a
      (fun i => (normalized B (corner Q.lengths b) i : ℝ))
      (fun i => (normalized B (corner Q.lengths c) i : ℝ))
      (TrialReplay.centeringFactor (B.U.hi : ℝ)) =
    TrialPolarMatrix.centered a
      (fun i => (normalized B (corner Q.lengths c) i : ℝ))
      (fun i => (normalized B (corner Q.lengths b) i : ℝ))
      (TrialReplay.centeringFactor (B.U.hi : ℝ)) := by
    funext i j
    exact TrialPolarMatrix.centered_swap a _ _ _ i j
  rcases le_total (cornerIndex b) (cornerIndex c) with h | h
  · simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_pow, Rat.cast_intCast, Basic.trialNormSq]
      using hFor b c hb hc h
  · rw [hSymm]
    simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_pow, Rat.cast_intCast, Basic.trialNormSq]
      using hFor c b hc hb h

end Bolza.KYFiniteReplay.TrialLowerReplay

#print axioms Bolza.KYFiniteReplay.TrialLowerReplay.vertex_bounds
#print axioms Bolza.KYFiniteReplay.TrialLowerReplay.checked_trial
#print axioms Bolza.KYFiniteReplay.TrialLowerReplay.pairChecks_of_check
