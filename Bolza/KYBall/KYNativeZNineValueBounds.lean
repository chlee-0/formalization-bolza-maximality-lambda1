/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNineValueAnalytic
import Bolza.KYBall.KYNativeZSliceTrialReadout

/-! Norm bounds for the three remaining value rows from the column envelopes. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNineValueAnalytic

open KYNativeZEllipseDensity (densityC)
open KYNativeZEllipseDisk (diskC)
open KYNativeZFrontierJetCheck (Limits)
open KYNativeZSliceArithmetic (Sheet checks merge tableXY tableZ)
open KYNativeZSliceTrialReadout (ColumnInput trial_le)
open KYNativeZMassComplex (turnPartner)
open private translate turn from Bolza.KYBall.KYNativeZMassSum

theorem norm_bounds_of_columns {c : ℝ} {q t N : ℂ} {J S B C : ℝ}
    (hJ : ‖densityC c q t‖ ≤ J) (hS : ‖N‖ ≤ S / 3)
    (hA : ‖(trialColumns c q t).1‖ ≤ B)
    (hB : ‖(trialColumns c q t).2.1‖ ≤ B)
    (hC : ‖(trialColumns c q t).2.2‖ ≤ C) :
    ‖f2C c q t‖ ≤ J * (2 * B + C) ^ 2 ∧
    ‖sfC N c q t‖ ≤ S * (2 * B + C) ∧
    ‖u2C c q t‖ ≤ J * (2 * (B + C) ^ 2 + 4 * B ^ 2) / 3 := by
  rcases hTriple : trialColumns c q t with ⟨a, b, d⟩
  simp only [hTriple] at hA hB hC
  have hSum : ‖a + b + d‖ ≤ 2 * B + C := by
    have h := (norm_add_le (a + b) d).trans (add_le_add ((norm_add_le a b).trans (add_le_add hA hB)) hC)
    simpa only [two_mul] using h
  have hU₁ := (norm_sub_le b d).trans (add_le_add hB hC)
  have hU₂ : ‖d - a‖ ≤ B + C := by
    simpa only [add_comm C B] using (norm_sub_le d a).trans (add_le_add hC hA)
  have hU₃ : ‖a - b‖ ≤ 2 * B := by
    simpa only [two_mul] using (norm_sub_le a b).trans (add_le_add hA hB)
  have hU : ‖(b - d) ^ 2 + (d - a) ^ 2 + (a - b) ^ 2‖ ≤
      2 * (B + C) ^ 2 + 4 * B ^ 2 := by
    have h := (norm_add_le ((b - d) ^ 2 + (d - a) ^ 2) ((a - b) ^ 2)).trans
      (add_le_add (norm_add_le ((b - d) ^ 2) ((d - a) ^ 2)) le_rfl)
    rw [norm_pow, norm_pow, norm_pow] at h
    calc
      _ ≤ _ := h
      _ ≤ (B + C) ^ 2 + (B + C) ^ 2 + (2 * B) ^ 2 :=
        add_le_add (add_le_add (pow_le_pow_left₀ (norm_nonneg _) hU₁ 2)
          (pow_le_pow_left₀ (norm_nonneg _) hU₂ 2)) (pow_le_pow_left₀ (norm_nonneg _) hU₃ 2)
      _ = _ := by ring
  have hJ₀ := (norm_nonneg _).trans hJ
  have hS₀ : 0 ≤ S / 3 := (norm_nonneg _).trans hS
  have h3 : ‖(3 : ℂ)‖ = 3 := by norm_num
  simp only [f2C, sfC, u2C, hTriple, norm_mul, norm_div, norm_pow, h3]
  refine ⟨mul_le_mul hJ (pow_le_pow_left₀ (norm_nonneg _) hSum 2) (by positivity) hJ₀, ?_, ?_⟩
  · calc
      _ ≤ (3 * (S / 3)) * (2 * B + C) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hSum (norm_nonneg _)
          (mul_nonneg (by norm_num) hS₀)
      _ = _ := by ring
  · exact div_le_div_of_nonneg_right (mul_le_mul hJ hU (norm_nonneg _) hJ₀) (by norm_num)

/-- Read the value rows against the sheet, given its pointwise field bound.
The field bound has the density and the factor (1/3) already included. -/
theorem norm_bounds_of_sheet {c : ℝ} {q t N : ℂ} {L : Limits} {S : Sheet} {M : Fin 9 → ℚ}
    (hChecks : (checks tableXY tableZ L S M).all id = true)
    (hXY : 0 ≤ S.xy.radialPower) (hZ : 0 ≤ S.z.radialPower)
    (hDensity : ‖densityC c q t‖ ≤ (L.density : ℝ))
    (hField : ‖N‖ ≤ (L.density : ℝ) * (2 * (S.field.xy : ℝ) ^ 2 + (S.field.z : ℝ) ^ 2) / 3)
    (hX : ColumnInput (merge L).xy (17 / 20)
      (translate (diskC c q t)) (translate (diskC c q (-t))))
    (hY : ColumnInput (merge L).xy (17 / 20)
      (translate (turn (diskC c q t))) (translate (turnPartner (diskC c q (-t)))))
    (hMid : ColumnInput (merge L).z (2 / 5) (diskC c q t) (diskC c q (-t))) :
    ‖f2C c q t‖ ≤ (M 0 : ℝ) ∧ ‖sfC N c q t‖ ≤ (M 5 : ℝ) ∧ ‖u2C c q t‖ ≤ (M 6 : ℝ) := by
  obtain ⟨hDataXY, hDataZ⟩ := KYNativeZSliceSheetSound.trial_data hChecks
  have hSqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hCentreXY : ((17 / 20 : ℚ) : ℝ) ≤ Real.sqrt 2 :=
    (by norm_num : ((17 / 20 : ℚ) : ℝ) ≤ 1).trans hSqrt
  have hCentreZ : ((2 / 5 : ℚ) : ℝ) ≤ Real.sqrt 2 :=
    (by norm_num : ((2 / 5 : ℚ) : ℝ) ≤ 1).trans hSqrt
  obtain ⟨hF2, hSF, hU2⟩ := norm_bounds_of_columns hDensity hField
    (trial_le hDataXY hXY hCentreXY hX) (trial_le hDataXY hXY hCentreXY hY)
    (trial_le hDataZ hZ hCentreZ hMid)
  have h₀ := KYNativeZSliceSheetSound.row_budget hChecks 0
  have h₅ := KYNativeZSliceSheetSound.row_budget hChecks 5
  have h₆ := KYNativeZSliceSheetSound.row_budget hChecks 6
  change L.density * (2 * S.xy.trial ^ 2 + S.z.trial ^ 2) ^ 2 ≤ M 0 at h₀
  change L.density * (2 * S.xy.trial ^ 2 + S.z.trial ^ 2) *
    (2 * S.field.xy ^ 2 + S.field.z ^ 2) ≤ M 5 at h₅
  change L.density * (2 * (S.xy.trial ^ 2 + S.z.trial ^ 2) ^ 2 + 4 * S.xy.trial ^ 4) / 3 ≤ M 6 at h₆
  refine ⟨hF2.trans (by exact_mod_cast h₀), hSF.trans ?_, hU2.trans ?_⟩
  · rw [mul_right_comm]
    exact_mod_cast h₅
  · rw [← pow_mul]
    exact_mod_cast h₆

end Bolza.KYBall.KYNativeZNineValueAnalytic

#print axioms Bolza.KYBall.KYNativeZNineValueAnalytic.norm_bounds_of_columns
#print axioms Bolza.KYBall.KYNativeZNineValueAnalytic.norm_bounds_of_sheet
