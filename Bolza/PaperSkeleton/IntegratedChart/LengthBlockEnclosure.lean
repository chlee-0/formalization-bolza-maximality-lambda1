/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthSliceTrapezoid

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthBlockEnclosure

open KYBall.KYNativeZQuadrature (Rule)
open KYFiniteReplay.Analytic
open KYFiniteReplay.Basic (Problem Trial)
open PaperSkeleton.Theta (Lengths Triple)
open LengthMap (lengthEnergy lengthEnergy_le_eval_of_rule23_on_range programRule)

/-- A block whose center lies at least (0.065) from the endpoints
of the supported range has all its cuffs in that range. -/
theorem lengths_in_range (B : Block) (l : Lengths) (hl : B.contains l)
    (hcenter : ∀ i, (2795 / 1000 : ℚ) ≤ B.center i ∧ B.center i ≤ 3445 / 1000) :
    ∀ i, 2.73 ≤ l.val i ∧ l.val i ≤ 3.51 := by
  intro i
  have hxi : |(l.val i - (B.center i : ℝ)) / (65 / 1000)| ≤ 1 := hl i
  have hleft := (le_div_iff₀ (by norm_num : (0 : ℝ) < 65 / 1000)).mp (abs_le.mp hxi).1
  have hright := (div_le_iff₀ (by norm_num : (0 : ℝ) < 65 / 1000)).mp (abs_le.mp hxi).2
  have hlo : ((2795 / 1000 : ℚ) : ℝ) ≤ (B.center i : ℝ) :=
    Rat.cast_le.mpr (hcenter i).1
  have hhi : (B.center i : ℝ) ≤ ((3445 / 1000 : ℚ) : ℝ) :=
    Rat.cast_le.mpr (hcenter i).2
  push_cast at hlo hhi
  exact ⟨by linarith only [hlo, hleft], by linarith only [hhi, hright]⟩

/-- The enclosed length polynomial bounds the order-23 quadrature on a block. -/
def LengthBound (B : Block) (Q : Rule 23) : Prop :=
  ∃ q : Fin 10 → ℝ, (∀ k, (B.q k).contains (q k)) ∧
    ∀ l : Lengths, B.contains l → programRule l.val Q Q ≤ eval q (B.xi l) - 1 / 1000000

/-- One area bound and enclosed trial coefficients on the whole block. -/
def TrialBound (problem : Problem) (B : Block) : Prop :=
  ∃ U : ℝ, B.U.contains U ∧ 0 ≤ U ∧ U < Real.pi ∧
    ∀ l : Lengths, B.contains l → ∃ a : Coefficients,
      (∀ e k, (B.P e k).contains (a.P e k)) ∧ (∀ i k, (B.H i k).contains (a.H i k)) ∧
      ∀ (u : Triple) (z : Trial),
        let y := trialColumn u z
        problem.trialDeficit ⟨l, u⟩ z ≤ a.quadratic (B.xi l) y +
          (383818 / 100000) / (2 * Real.pi - 2 * U) * (a.mean (B.xi l) y) ^ 2

/-- Combine a fixed enclosed length polynomial with the remaining block data.
The trial polynomials may still depend on the length. -/
theorem blockEnclosure_of_rule23 (problem : Problem) (B : Block) (Q : Rule 23)
    (hcenter : ∀ i, (2795 / 1000 : ℚ) ≤ B.center i ∧ B.center i ≤ 3445 / 1000)
    (hLength : ∀ (l : Lengths) (u : Triple), problem.lengthEnergy ⟨l, u⟩ = lengthEnergy l.val)
    (hQ : LengthBound B Q) (hTrial : TrialBound problem B) :
    BlockEnclosure problem B := by
  unfold LengthBound at hQ
  unfold TrialBound at hTrial
  obtain ⟨q, hq, hRule⟩ := hQ
  obtain ⟨U, hU, hUzero, hUpi, hLocal⟩ := hTrial
  refine ⟨U, hU, hUzero, hUpi, ?_⟩
  intro l hl
  obtain ⟨a, hP, hH, hTrialBound⟩ := hLocal l hl
  let coeffs : Coefficients := { a with q := q }
  have hRange := lengths_in_range B l hl hcenter
  have hLengthBound : lengthEnergy l.val ≤ eval coeffs.q (B.xi l) :=
    lengthEnergy_le_eval_of_rule23_on_range Q B l coeffs
      (fun i => (hRange i).1) (fun i => (hRange i).2) (hRule l hl)
  exact ⟨coeffs, ⟨hP, hH, hq⟩, fun u => ⟨(hLength l u).le.trans hLengthBound, hTrialBound u⟩⟩

end Bolza.PaperSkeleton.IntegratedChart.LengthBlockEnclosure

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthBlockEnclosure.lengths_in_range
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthBlockEnclosure.blockEnclosure_of_rule23
