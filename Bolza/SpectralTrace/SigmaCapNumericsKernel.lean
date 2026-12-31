/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.SigmaCapNumericsKernel

open Real

def kα (α x : ℝ) : ℝ := cosh (x / 2) / (cosh x - α)

def s : ℝ := Real.sqrt 2 / 2

def kσ (x : ℝ) : ℝ :=
  -(1 / 4) * (kα s x + kα (-s) x + kα 0 x) + (7 / 8) * kα (-1) x

private theorem s_sq : s ^ 2 = 1 / 2 := by
  unfold s
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem s_lt_one : s < 1 := by
  have hs : 0 ≤ s := by unfold s; positivity
  by_contra! h
  nlinarith only [s_sq, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s + 1 by positivity)]

private theorem continuous_kα {α : ℝ} (h : α < 1) : Continuous (kα α) := by
  unfold kα
  apply Continuous.div (by fun_prop) (by fun_prop)
  intro x
  exact (sub_pos.mpr (h.trans_le (Real.one_le_cosh x))).ne'

theorem kσ_continuous : Continuous kσ := by
  have hs : 0 ≤ s := by unfold s; positivity
  unfold kσ
  exact (continuous_const.mul
    (((continuous_kα s_lt_one).add (continuous_kα (by linarith))).add
      (continuous_kα (by norm_num)))).add (continuous_const.mul (continuous_kα (by norm_num)))

private theorem cosh_three_fifths : cosh (3 / 5) < 6 / 5 := by
  have he := Real.exp_bound' (x := (3 / 5 : ℝ) ^ 2 / 2) (by norm_num)
    (by norm_num) (n := 4) (by norm_num)
  have h := Real.cosh_le_exp_half_sq (3 / 5 : ℝ)
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  norm_num at h
  linarith

private theorem cosh_six_fifths : cosh (6 / 5) < 2 := by
  rw [show (6 / 5 : ℝ) = 2 * (3 / 5) by norm_num, Real.cosh_two_mul, Real.sinh_sq]
  have h := cosh_three_fifths
  have hc := Real.one_le_cosh (3 / 5 : ℝ)
  nlinarith only [mul_nonneg (sub_nonneg.mpr h.le)
    (show 0 ≤ (6 / 5 : ℝ) + cosh (3 / 5) by linarith)]

private theorem kσ_factor (x : ℝ) :
    kσ x = cosh (x / 2) *
      (-(1 / 4) * (2 * cosh x / (cosh x ^ 2 - 1 / 2) + 1 / cosh x) +
        (7 / 8) / (cosh x + 1)) := by
  let u := cosh x
  have hu : 1 ≤ u := Real.one_le_cosh x
  have hs : 0 ≤ s := by unfold s; positivity
  have h₁ : 0 < u - s := sub_pos.mpr (s_lt_one.trans_le hu)
  have h₂ : 0 < u - -s := by linarith
  have hprod : (u - s) * (u - -s) = u ^ 2 - 1 / 2 := by
    rw [← s_sq]
    ring
  have hsum : 1 / (u - s) + 1 / (u - -s) = 2 * u / (u ^ 2 - 1 / 2) := by
    rw [← hprod]
    field_simp [h₁.ne', h₂.ne'] <;> ring
  unfold kσ kα
  change -(1 / 4) * (cosh (x / 2) / (u - s) + cosh (x / 2) / (u - -s) +
    cosh (x / 2) / (u - 0)) + (7 / 8) * (cosh (x / 2) / (u - -1)) = _
  rw [sub_zero, sub_neg_eq_add, ← hsum]
  ring

private theorem denominator_pos {u : ℝ} (hu : 1 ≤ u) : 0 < u ^ 2 - 1 / 2 := by
  nlinarith only [hu, sq_nonneg (u - 1)]

private theorem factor_nonpos {u : ℝ} (hu : 1 ≤ u) (hU : u ≤ 2) :
    -(1 / 4) * (2 * u / (u ^ 2 - 1 / 2) + 1 / u) + (7 / 8) / (u + 1) ≤ 0 := by
  have hp : 0 < u := by linarith
  have hp' : 0 < u + 1 := by linarith
  have h₁ : 2 / u ≤ 2 * u / (u ^ 2 - 1 / 2) := by
    rw [div_le_div_iff₀ hp (denominator_pos hu)]
    nlinarith
  have h₂ : (7 / 8) / (u + 1) ≤ (3 / 4) / u := by
    rw [div_le_div_iff₀ hp' hp]
    linarith
  rw [show (3 / 4 : ℝ) / u = (1 / 4) * (2 / u + 1 / u) by ring] at h₂
  linarith

private theorem factor_le {u : ℝ} (hu : 1 ≤ u) (hU : u ≤ 6 / 5) :
    -(1 / 4) * (2 * u / (u ^ 2 - 1 / 2) + 1 / u) + (7 / 8) / (u + 1) ≤ -19 / 48 := by
  have hp : 0 < u := by linarith
  have h₁ : (5 / 2 : ℝ) ≤ 2 * u / (u ^ 2 - 1 / 2) := by
    rw [le_div_iff₀ (denominator_pos hu)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hU) (show 0 ≤ (5 / 2) * u + 1 by linarith)]
  have h₂ : (5 / 6 : ℝ) ≤ 1 / u := by
    rw [le_div_iff₀ hp]
    linarith
  have h₃ : (7 / 8 : ℝ) / (u + 1) ≤ 7 / 16 := by
    rw [div_le_iff₀ (show 0 < u + 1 by linarith)]
    linarith
  linarith

theorem kσ_nonpos {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 6 / 5) : kσ x ≤ 0 := by
  have hu : cosh x ≤ 2 :=
    (cosh_strictMonoOn.monotoneOn hx (by norm_num : (6 / 5 : ℝ) ∈ Set.Ici 0) h).trans
      cosh_six_fifths.le
  rw [kσ_factor]
  exact mul_nonpos_of_nonneg_of_nonpos (cosh_pos _).le (factor_nonpos (one_le_cosh x) hu)

theorem kσ_le {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3 / 5) : kσ x ≤ -19 / 48 := by
  have hu : cosh x ≤ 6 / 5 :=
    (cosh_strictMonoOn.monotoneOn hx (by norm_num : (3 / 5 : ℝ) ∈ Set.Ici 0) h).trans
      cosh_three_fifths.le
  rw [kσ_factor]
  refine (mul_le_mul_of_nonneg_left (factor_le (one_le_cosh x) hu) (cosh_pos _).le).trans ?_
  nlinarith only [one_le_cosh (x / 2)]

end Bolza.SpectralTrace.SigmaCapNumericsKernel
