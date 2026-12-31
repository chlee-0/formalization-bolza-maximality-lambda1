/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.LengthReplayBounds
import Bolza.KYFiniteReplay.TrialPolarMatrix

noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.TrialReplay

open Analytic (Basis Block Coefficients Tables trialColumn)
open Basic (Bits Cell Problem Trial trialNormSq)
open LengthReplayBounds (corner normalized normalized_vertices)
open Replay (Action InBlock)
open TrialPhaseMatrix (cosineSlot score)

def centeringFactor (U : ℝ) : ℝ := (383818 / 100000) / (2 * Real.pi - 2 * U)

/-- One pair of ordered length corners requires six diagonal signs and
the upper bound at the 27 choices of phase vertices. -/
structure VertexBounds (Q : Cell) (z : Trial) (M : Basis → Basis → ℝ) (upper : ℝ) : Prop where
  cosine_nonneg : ∀ i, 0 ≤ M (.inl (cosineSlot i)) (.inl (cosineSlot i))
  sine_nonneg : ∀ i, 0 ≤ M (.inr i) (.inr i)
  score_le : ∀ pick : Fin 3 → Fin 3, score M z (fun i =>
    PhaseTriangle.vertex (Real.pi * (Q.twists i).lo) (Real.pi * (Q.twists i).hi) (pick i)) ≤ upper

/-- Use the stored upper endpoint of `U` as the common centering input
for all polarized pairs. The physical estimate is monotone in `U`. -/
theorem checked_trial {problem : Problem} {data : Tables} {Q : Cell}
    {slot column : Nat} {upper : ℚ} {B : Block} {z : Trial}
    (hUpper : upper < -1 / 10000) (hLookup : data.blocks[slot]? = some B)
    (hColumn : data.columns[column]? = some z) (hz : z ≠ 0) (hInBlock : InBlock Q B)
    (hWidth : 0 < Q.lengths.width) (hIndex : Monotone Q.lengths.index)
    (hArea : B.U.hi < data.scalars.pi.lo)
    (hTwists : ∀ i, (Q.twists i).hi - (Q.twists i).lo ≤ 1 / 2)
    (hPairs : Analytic.ScalarEnclosure problem data.scalars →
      ∀ a : Coefficients, a.enclosed B →
      ∀ b c : Bits, Monotone (corner Q.lengths b) → Monotone (corner Q.lengths c) →
      VertexBounds Q z (TrialPolarMatrix.centered a (fun i => normalized B (corner Q.lengths b) i)
        (fun i => normalized B (corner Q.lengths c) i) (centeringFactor (B.U.hi : ℝ)))
        ((upper : ℝ) * trialNormSq z)) :
    Action.checked problem data Q (.trial slot column upper) := by
  refine ⟨hUpper, B, z, hLookup, hInBlock, hColumn, hz, ?_⟩
  intro hBlock hScalars p hp hx
  have hBox (i : Fin 3) : (Q.lengths.lo i : ℝ) ≤ p.lengths.val i ∧
      p.lengths.val i ≤ (Q.lengths.hi i : ℝ) := hx (.inl i)
  have hu (i : Fin 3) : (Q.twists i).contains (p.ratios i) := hx (.inr i)
  obtain ⟨U, hU, _, _, hCoeffs⟩ := hBlock
  obtain ⟨a, ha, hPhysical⟩ := hCoeffs p.lengths (hInBlock.contains p hx)
  obtain ⟨bits, w, hOrdered, hw₀, hw₁, hBarycenter⟩ :=
    normalized_vertices (B := B) (l := p.lengths) hWidth hIndex (problem.ordered p hp) hBox
  have hUπ : (B.U.hi : ℝ) < Real.pi := (Rat.cast_lt.mpr hArea).trans_le hScalars.1.1
  have hDen : 0 < 2 * Real.pi - 2 * (B.U.hi : ℝ) := by linarith only [hUπ]
  have hβ : 0 ≤ centeringFactor (B.U.hi : ℝ) := div_nonneg (by norm_num) hDen.le
  have hDenLe : 2 * Real.pi - 2 * (B.U.hi : ℝ) ≤ 2 * Real.pi - 2 * U := by
    linarith only [hU.2]
  have hβLe : centeringFactor U ≤ centeringFactor (B.U.hi : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hDen hDenLe
  have hWidthReal (i : Fin 3) : ((Q.twists i).hi : ℝ) - (Q.twists i).lo ≤ 1 / 2 := by
    have h : (((Q.twists i).hi - (Q.twists i).lo : ℚ) : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (hTwists i)
    simpa only [Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using h
  let v (j : Fin 4) (k : Fin 3) : ℝ := normalized B (corner Q.lengths (bits j)) k
  let y := trialColumn p.ratios z
  have hCentered := TrialPolarMatrix.centered_le_of_pairs a y v w hw₀ hw₁ hβ (by
    intro i j
    let M := TrialPolarMatrix.centered a (v i) (v j) (centeringFactor (B.U.hi : ℝ))
    have h := hPairs hScalars a ha (bits i) (bits j) (hOrdered i) (hOrdered j)
    exact TrialPhaseMatrix.score_le_of_vertices M z
      (TrialPolarMatrix.even_odd a (v i) (v j) (centeringFactor (B.U.hi : ℝ)))
      (TrialPolarMatrix.odd_even a (v i) (v j) (centeringFactor (B.U.hi : ℝ)))
      h.cosine_nonneg h.sine_nonneg
      (fun k => (Q.twists k).lo) (fun k => (Q.twists k).hi) p.ratios
      (fun k => (hu k).1) (fun k => (hu k).2) hWidthReal h.score_le)
  change a.quadratic (fun i => ∑ j, w j * v j i) y + centeringFactor (B.U.hi : ℝ) *
    (a.mean (fun i => ∑ j, w j * v j i) y) ^ 2 ≤ (upper : ℝ) * trialNormSq z at hCentered
  rw [show (fun i => ∑ j, w j * v j i) = B.xi p.lengths from hBarycenter] at hCentered
  have hPhysicalBound : problem.trialDeficit p z ≤
      a.quadratic (B.xi p.lengths) y + centeringFactor U * (a.mean (B.xi p.lengths) y) ^ 2 :=
    (hPhysical p.ratios).2 z
  have hPromote := mul_le_mul_of_nonneg_right hβLe (sq_nonneg (a.mean (B.xi p.lengths) y))
  exact hPhysicalBound.trans ((add_le_add le_rfl hPromote).trans hCentered)

end Bolza.KYFiniteReplay.TrialReplay

#print axioms Bolza.KYFiniteReplay.TrialReplay.checked_trial
