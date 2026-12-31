/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassTrialCaps
import Bolza.KYBall.KYNativeZEllipseRadicands

/-! Continue the actual mass from the checked disk and trial caps. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassSliceAnalytic

open Complex Set
open ThinPartEllipseDomain (ellipse)
open KYNativeZEllipseDisk (branchC diskC radicand)
open KYNativeZMassComplex (massC)
open KYNativeZMassTrialCaps (Caps)

theorem analytic_of_frontier {r c W X K Y : ℝ} {Q T : ℂ → ℂ}
    (hr : 1 < r) (hc : 0 < c) (hW : W < 1) (hX : X < 1) (hX₀ : 0 ≤ X)
    (hXY : X + Y < 1) (hK : K * (1 + X) / 2 < 1)
    (hQ : AnalyticOnNhd ℂ Q (ellipse 0 1 r))
    (hT : AnalyticOnNhd ℂ T (ellipse 0 1 r))
    (hRad : ∀ z ∈ ellipse 0 1 r, 0 < (radicand (Q z) (T z)).re)
    (hA : ∀ z ∈ ellipse 0 1 r, 0 < (1 + I * T z).re)
    (hB : ∀ z ∈ ellipse 0 1 r, 0 < (1 - I * T z).re)
    (hBranch : ∀ z ∈ frontier (ellipse 0 1 r),
      ‖branchC (Q z) (T z) ^ 4‖ ≤ W ∧ ‖branchC (Q z) (-T z) ^ 4‖ ≤ W)
    (hTrial : ∀ z ∈ frontier (ellipse 0 1 r),
      Caps X K Y (diskC c (Q z) (T z)) (diskC c (Q z) (-T z))) :
    AnalyticOnNhd ℂ (fun z => massC c (Q z) (T z)) (ellipse 0 1 r) := by
  obtain ⟨hf, hg, hDensity⟩ := KYNativeZEllipseDensitySlice.disks_and_density_analytic
    hr hc hW hX hQ hT hRad hA hB hBranch (fun z hz => (hTrial z hz).1)
  exact KYNativeZMassAnalytic.mass_analytic hr hX₀ hXY hK hX hf hg hDensity hTrial

theorem q_slice {c t : ℝ} (hc : 0 < c) (ht : t ∈ Icc (0 : ℝ) 1)
    (hBranch : ∀ q ∈ frontier (ellipse 0 1 2),
      ‖branchC q t ^ 4‖ ≤ 31 / 100 ∧ ‖branchC q (-(t : ℂ)) ^ 4‖ ≤ 31 / 100)
    (hTrial : ∀ q ∈ frontier (ellipse 0 1 2),
      Caps (1 / 5) (49 / 50) (79 / 100) (diskC c q t) (diskC c q (-(t : ℂ)))) :
    AnalyticOnNhd ℂ (fun q => massC c q t) (ellipse 0 1 2) := by
  have hRad (q : ℂ) (hq : q ∈ ellipse 0 1 2) : 0 < (radicand q t).re :=
    (by norm_num : (0 : ℝ) < 175 / 256).trans_le (KYNativeZEllipseRadicands.q_slice_radicand hq ht)
  have hA : 0 < (1 + I * (t : ℂ)).re := by simp [mul_re]
  have hB : 0 < (1 - I * (t : ℂ)).re := by simp [mul_re]
  exact analytic_of_frontier (Q := id) (T := fun _ => (t : ℂ))
    (W := 31 / 100) (X := 1 / 5) (K := 49 / 50) (Y := 79 / 100)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_const) hRad
    (fun _ _ => hA) (fun _ _ => hB) hBranch hTrial

theorem t_slice {c q : ℝ} (hc : 0 < c)
    (hBranch : ∀ t ∈ frontier (ellipse 0 1 3),
      ‖branchC q t ^ 4‖ ≤ 31 / 100 ∧ ‖branchC q (-t) ^ 4‖ ≤ 31 / 100)
    (hTrial : ∀ t ∈ frontier (ellipse 0 1 3),
      Caps (19 / 100) (49 / 50) (4 / 5) (diskC c q t) (diskC c q (-t))) :
    AnalyticOnNhd ℂ (fun t => massC c q t) (ellipse 0 1 3) := by
  have hRad (t : ℂ) (ht : t ∈ ellipse 0 1 3) : 0 < (radicand q t).re :=
    zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q ht)
  exact analytic_of_frontier (Q := fun _ => (q : ℂ)) (T := id)
    (W := 31 / 100) (X := 19 / 100) (K := 49 / 50) (Y := 4 / 5)
    (by norm_num) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_id) hRad
    (fun _ ht => (KYNativeZEllipseRadicands.t_slice_root_args ht).1)
    (fun _ ht => (KYNativeZEllipseRadicands.t_slice_root_args ht).2) hBranch hTrial

end Bolza.KYBall.KYNativeZMassSliceAnalytic

#print axioms Bolza.KYBall.KYNativeZMassSliceAnalytic.analytic_of_frontier
#print axioms Bolza.KYBall.KYNativeZMassSliceAnalytic.q_slice
#print axioms Bolza.KYBall.KYNativeZMassSliceAnalytic.t_slice
