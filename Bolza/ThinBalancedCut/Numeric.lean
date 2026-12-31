/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.Integrals
public import Bolza.PaperSkeleton.Constants
public import Bolza.ThinPartCollar

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.Numeric
open Bolza.PaperSkeleton.Constants
open Bolza.ThinBalancedCut.Integrals

def width : ℝ := 373 / 500

private theorem width_pos : 0 < width := by norm_num [width]

private theorem sinh_width_upper : Real.sinh width < (8171446 / 10000000 : ℝ) := by
  have hp := ThinPartCollar.exp_bounds (373 / 500) (by norm_num)
  have hn := ThinPartCollar.exp_bounds (-373 / 500) (by norm_num)
  norm_num [Finset.sum_range_succ] at hp hn
  rw [width, Real.sinh_eq]
  linarith [hp.2, hn.1]

private def dUpper : ℝ :=
  ThinPartCollar.piUpper ^ 2 * (8171446 / 10000000) /
    (2 * (width ^ 2 + ThinPartCollar.piLower ^ 2))

private def eUpper : ℝ := (ThinPartCollar.piUpper / (2 * width)) ^ 2 * dUpper

private theorem pi_sq_bounds :
    ThinPartCollar.piLower ^ 2 ≤ Real.pi ^ 2 ∧ Real.pi ^ 2 ≤ ThinPartCollar.piUpper ^ 2 := by
  have hpL : 0 ≤ ThinPartCollar.piLower := by norm_num [ThinPartCollar.piLower]
  exact ⟨pow_le_pow_left₀ hpL ThinPartCollar.pi_bounds.1.le _,
    pow_le_pow_left₀ Real.pi_pos.le ThinPartCollar.pi_bounds.2.le _⟩

private theorem deficit_bounds : 0 ≤ deficit width ∧ deficit width ≤ dUpper := by
  have hs : 0 ≤ Real.sinh width := Real.sinh_nonneg_iff.mpr width_pos.le
  rw [deficit_eq width_pos]
  refine ⟨by positivity, div_le_div₀ (by positivity) ?_ ?_ ?_⟩
  · exact mul_le_mul pi_sq_bounds.2 sinh_width_upper.le hs (sq_nonneg _)
  · norm_num [width, ThinPartCollar.piLower]
  · linarith [pi_sq_bounds.1]

private theorem energy_bounds : 0 ≤ energy width ∧ energy width ≤ eUpper := by
  rw [energy_eq]
  refine ⟨mul_nonneg (sq_nonneg _) deficit_bounds.1, ?_⟩
  apply mul_le_mul _ deficit_bounds.2 deficit_bounds.1 (sq_nonneg _)
  have htwo : 0 < 2 * width := mul_pos (by norm_num) width_pos
  exact pow_le_pow_left₀ (div_nonneg Real.pi_pos.le htwo.le)
    (div_le_div_of_nonneg_right ThinPartCollar.pi_bounds.2.le htwo.le) _

private theorem denominator_lower :
    0 < 2 * ThinPartCollar.piLower - cutLength * dUpper := by
  norm_num [ThinPartCollar.piLower, ThinPartCollar.piUpper, cutLength, dUpper, width]

private theorem rational_comparison :
    cutLength * eUpper / (2 * ThinPartCollar.piLower - cutLength * dUpper) ≤ cutBound := by
  norm_num [ThinPartCollar.piLower, ThinPartCollar.piUpper, cutLength, cutBound,
    eUpper, dUpper, width]

/-- The inclusive cut length gives positive mass budget and the manuscript's scalar bound. -/
theorem cut_budget {L : ℝ} (hL : 0 ≤ L) (hcut : L ≤ cutLength) :
    0 < 2 * Real.pi - L * deficit width ∧
      L * energy width / (2 * Real.pi - L * deficit width) ≤ cutBound := by
  have hcut₀ : 0 ≤ cutLength := by norm_num [cutLength]
  have hd := mul_le_mul hcut deficit_bounds.2 deficit_bounds.1 hcut₀
  have he := mul_le_mul hcut energy_bounds.2 energy_bounds.1 hcut₀
  have hden : 2 * ThinPartCollar.piLower - cutLength * dUpper ≤
      2 * Real.pi - L * deficit width := by
    linarith [ThinPartCollar.pi_bounds.1]
  refine ⟨denominator_lower.trans_le hden, ?_⟩
  exact (div_le_div₀ ((mul_nonneg hL energy_bounds.1).trans he) he
    denominator_lower hden).trans rational_comparison

/-- Each actual side quotient is bounded once its energy and mass satisfy the cut budgets. -/
theorem rayleigh_budget {L M E : ℝ} (hL : 0 ≤ L) (hcut : L ≤ cutLength)
    (hE : 0 ≤ E) (henergy : E ≤ L * energy width)
    (hmass : 2 * Real.pi - L * deficit width ≤ M) :
    0 < M ∧ E / M ≤ cutBound := by
  obtain ⟨hpos, hbound⟩ := cut_budget hL hcut
  exact ⟨hpos.trans_le hmass, (div_le_div₀ (hE.trans henergy) henergy hpos hmass).trans hbound⟩

end Bolza.ThinBalancedCut.Numeric
