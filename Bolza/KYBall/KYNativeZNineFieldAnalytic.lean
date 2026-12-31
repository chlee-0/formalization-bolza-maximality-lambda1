/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.Ac0060KyNineIntegrands.Analytic
import Bolza.KYBall.KYNativeZNineValueAnalytic
import Bolza.KYBall.KYNativeZMassSliceCertified

/-! The checked frontier guards give the n2 continuation and the three value continuations
on both quadrature ellipses. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNineFieldAnalytic

open Complex Set
open Bolza.Ac0060KyNineIntegrands (n2C)
open ThinPartEllipseDomain (ellipse)
open ThinPartEllipseCorrection (frontier_bound)
open KYNativeZEllipseDisk (radicand branchC diskC branch_analyticOnNhd)
open KYNativeZMassTrialCaps (Caps)
open KYNativeZNineValueAnalytic (f2C sfC u2C)
open private q_branches t_branches q_trial t_trial from Bolza.KYBall.KYNativeZMassSliceCertified

theorem value_rows_of_frontier {r c W X K Y : ℝ} {Q T : ℂ → ℂ}
    (hr : 1 < r) (hc : 0 < c) (hW : W < 1) (hX : X < 1) (hX₀ : 0 ≤ X)
    (hXY : X + Y < 1) (hK : K * (1 + X) / 2 < 1)
    (hQ : AnalyticOnNhd ℂ Q (ellipse 0 1 r)) (hT : AnalyticOnNhd ℂ T (ellipse 0 1 r))
    (hRad : ∀ p ∈ ellipse 0 1 r, 0 < (radicand (Q p) (T p)).re)
    (hA : ∀ p ∈ ellipse 0 1 r, 0 < (1 + I * T p).re)
    (hB : ∀ p ∈ ellipse 0 1 r, 0 < (1 - I * T p).re)
    (hBranch : ∀ p ∈ frontier (ellipse 0 1 r),
      ‖branchC (Q p) (T p) ^ 4‖ ≤ W ∧ ‖branchC (Q p) (-T p) ^ 4‖ ≤ W)
    (hTrial : ∀ p ∈ frontier (ellipse 0 1 r),
      Caps X K Y (diskC c (Q p) (T p)) (diskC c (Q p) (-T p))) :
    AnalyticOnNhd ℂ (fun p => n2C c (Q p) (T p)) (ellipse 0 1 r) ∧
    AnalyticOnNhd ℂ (fun p => f2C c (Q p) (T p)) (ellipse 0 1 r) ∧
    AnalyticOnNhd ℂ (fun p => sfC (n2C c (Q p) (T p)) c (Q p) (T p)) (ellipse 0 1 r) ∧
    AnalyticOnNhd ℂ (fun p => u2C c (Q p) (T p)) (ellipse 0 1 r) := by
  obtain ⟨hf, hg, hDensity⟩ := KYNativeZEllipseDensitySlice.disks_and_density_analytic
    hr hc hW hX hQ hT hRad hA hB hBranch (fun p hp => (hTrial p hp).1)
  have hTs : AnalyticOnNhd ℂ (fun p => -T p) (ellipse 0 1 r) := fun p hp => (hT p hp).neg
  have hRadS (p : ℂ) (hp : p ∈ ellipse 0 1 r) : 0 < (radicand (Q p) (-T p)).re := by
    simpa only [radicand, neg_sq] using hRad p hp
  have hEuler : AnalyticOnNhd ℂ (fun p => branchC (Q p) (T p) ^ 4) (ellipse 0 1 r) :=
    fun p hp => (branch_analyticOnNhd hQ hT hRad p hp).pow 4
  have hEulerS : AnalyticOnNhd ℂ (fun p => branchC (Q p) (-T p) ^ 4) (ellipse 0 1 r) :=
    fun p hp => (branch_analyticOnNhd hQ hTs hRadS p hp).pow 4
  have hE (p : ℂ) (hp : p ∈ ellipse 0 1 r) : (branchC (Q p) (T p) ^ 4).re < 1 :=
    (re_le_norm _).trans_lt ((frontier_bound _ 0 1 r W zero_lt_one hr hEuler
      (fun p hp => (hBranch p hp).1) p hp).trans_lt hW)
  have hEs (p : ℂ) (hp : p ∈ ellipse 0 1 r) : (branchC (Q p) (-T p) ^ 4).re < 1 :=
    (re_le_norm _).trans_lt ((frontier_bound _ 0 1 r W zero_lt_one hr hEulerS
      (fun p hp => (hBranch p hp).2) p hp).trans_lt hW)
  have hP (p : ℂ) (hp : p ∈ ellipse 0 1 r) :
      ‖diskC c (Q p) (T p) * diskC c (Q p) (-T p)‖ < 1 :=
    (frontier_bound _ 0 1 r X zero_lt_one hr (fun p hp => (hf p hp).mul (hg p hp))
      (fun p hp => (hTrial p hp).1) p hp).trans_lt hX
  have hN := Bolza.Ac0060KyNineIntegrands.Analytic.n2C_analytic hc hQ hT hRad hA hB hE hEs hP
  exact ⟨hN, KYNativeZNineValueAnalytic.analytic_of_frontier hr hX₀ hXY hK hX
    hf hg hDensity hN hTrial⟩

theorem q_value_rows {c t : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    AnalyticOnNhd ℂ (fun q => n2C c q t) (ellipse 0 1 2) ∧
    AnalyticOnNhd ℂ (fun q => f2C c q t) (ellipse 0 1 2) ∧
    AnalyticOnNhd ℂ (fun q => sfC (n2C c q t) c q t) (ellipse 0 1 2) ∧
    AnalyticOnNhd ℂ (fun q => u2C c q t) (ellipse 0 1 2) := by
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 3125365948503 / 10^12).trans_le hc.1
  have hRad (q : ℂ) (hq : q ∈ ellipse 0 1 2) : 0 < (radicand q t).re :=
    (by norm_num : (0 : ℝ) < 175 / 256).trans_le (KYNativeZEllipseRadicands.q_slice_radicand hq ht)
  have hA : 0 < (1 + I * (t : ℂ)).re := by simp [mul_re]
  have hB : 0 < (1 - I * (t : ℂ)).re := by simp [mul_re]
  exact value_rows_of_frontier (Q := id) (T := fun _ => (t : ℂ))
    (W := 31 / 100) (X := 1 / 5) (K := 49 / 50) (Y := 79 / 100)
    (by norm_num) hc₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_const) hRad (fun _ _ => hA) (fun _ _ => hB)
    (fun _ hq => q_branches hc ht hq) (fun _ hq => q_trial hc ht hq)

theorem t_value_rows {c q : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) :
    AnalyticOnNhd ℂ (fun t => n2C c q t) (ellipse 0 1 3) ∧
    AnalyticOnNhd ℂ (fun t => f2C c q t) (ellipse 0 1 3) ∧
    AnalyticOnNhd ℂ (fun t => sfC (n2C c q t) c q t) (ellipse 0 1 3) ∧
    AnalyticOnNhd ℂ (fun t => u2C c q t) (ellipse 0 1 3) := by
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 3125365948503 / 10^12).trans_le hc.1
  have hRad (t : ℂ) (ht : t ∈ ellipse 0 1 3) : 0 < (radicand q t).re :=
    zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q ht)
  exact value_rows_of_frontier (Q := fun _ => (q : ℂ)) (T := id)
    (W := 31 / 100) (X := 19 / 100) (K := 49 / 50) (Y := 4 / 5)
    (by norm_num) hc₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_id) hRad
    (fun _ ht => (KYNativeZEllipseRadicands.t_slice_root_args ht).1)
    (fun _ ht => (KYNativeZEllipseRadicands.t_slice_root_args ht).2)
    (fun _ ht => t_branches hc hq ht) (fun _ ht => t_trial hc hq ht)

end Bolza.KYBall.KYNativeZNineFieldAnalytic

#print axioms Bolza.KYBall.KYNativeZNineFieldAnalytic.value_rows_of_frontier
#print axioms Bolza.KYBall.KYNativeZNineFieldAnalytic.q_value_rows
#print axioms Bolza.KYBall.KYNativeZNineFieldAnalytic.t_value_rows
