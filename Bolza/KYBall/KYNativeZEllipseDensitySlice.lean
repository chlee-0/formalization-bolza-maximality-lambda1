/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZEllipseDensityAnalytic
import Bolza.KYBall.KYNativeZEllipseInputs
import Bolza.KYBall.KYNativeZEllipseRadicands

/-! Holomorphy of the density on each filled ellipse follows from
frontier bounds applied first to the Euler arguments and then to the disk product. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseDensitySlice

open Complex Set
open ThinPartEllipseDomain (ellipse)
open ThinPartEllipseCorrection (frontier_bound)
open KYNativeZEllipseDisk (radicand branchC diskC branch_analyticOnNhd disk_analyticOnNhd)
open KYNativeZEllipseDensity (densityC)
open KYInverseSchwarzRows (lowerEuler)

private theorem lower_ne {w : ℂ} (hw : w.re < 1) : lowerEuler w ≠ 0 := by
  have h := NativeChamberSchwarzEulerNonzero.euler_re_pos (1 / 8) (1 / 4) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) w hw
  change 0 < (lowerEuler w).re at h
  intro he
  rw [he, zero_re] at h
  exact (lt_irrefl _ h)

theorem disks_and_density_analytic {r c W X : ℝ} {Q T : ℂ → ℂ}
    (hr : 1 < r) (hc : 0 < c) (hW : W < 1) (hX : X < 1)
    (hQ : AnalyticOnNhd ℂ Q (ellipse 0 1 r))
    (hT : AnalyticOnNhd ℂ T (ellipse 0 1 r))
    (hRad : ∀ z ∈ ellipse 0 1 r, 0 < (radicand (Q z) (T z)).re)
    (hA : ∀ z ∈ ellipse 0 1 r, 0 < (1 + I * T z).re)
    (hB : ∀ z ∈ ellipse 0 1 r, 0 < (1 - I * T z).re)
    (hBranch : ∀ z ∈ frontier (ellipse 0 1 r),
      ‖branchC (Q z) (T z) ^ 4‖ ≤ W ∧ ‖branchC (Q z) (-T z) ^ 4‖ ≤ W)
    (hProduct : ∀ z ∈ frontier (ellipse 0 1 r),
      ‖diskC c (Q z) (T z) * diskC c (Q z) (-T z)‖ ≤ X) :
    AnalyticOnNhd ℂ (fun z => diskC c (Q z) (T z)) (ellipse 0 1 r) ∧
    AnalyticOnNhd ℂ (fun z => diskC c (Q z) (-T z)) (ellipse 0 1 r) ∧
    AnalyticOnNhd ℂ (fun z => densityC c (Q z) (T z)) (ellipse 0 1 r) := by
  have hTs : AnalyticOnNhd ℂ (fun z => -T z) (ellipse 0 1 r) := fun z hz => (hT z hz).neg
  have hRadS : ∀ z ∈ ellipse 0 1 r, 0 < (radicand (Q z) (-T z)).re := by
    intro z hz
    simpa only [radicand, neg_sq] using hRad z hz
  have hBs : ∀ z ∈ ellipse 0 1 r, 0 < (1 + I * -T z).re := by
    intro z hz
    simpa only [mul_neg, ← sub_eq_add_neg] using hB z hz
  have hE : AnalyticOnNhd ℂ (fun z => branchC (Q z) (T z) ^ 4) (ellipse 0 1 r) :=
    fun z hz => ((branch_analyticOnNhd hQ hT hRad) z hz).pow 4
  have hEs : AnalyticOnNhd ℂ (fun z => branchC (Q z) (-T z) ^ 4) (ellipse 0 1 r) :=
    fun z hz => ((branch_analyticOnNhd hQ hTs hRadS) z hz).pow 4
  have hWre (z : ℂ) (hz : z ∈ ellipse 0 1 r) : (branchC (Q z) (T z) ^ 4).re < 1 :=
    (re_le_norm _).trans_lt ((frontier_bound _ 0 1 r W zero_lt_one hr hE
      (fun w hw => (hBranch w hw).1) z hz).trans_lt hW)
  have hWsre (z : ℂ) (hz : z ∈ ellipse 0 1 r) : (branchC (Q z) (-T z) ^ 4).re < 1 :=
    (re_le_norm _).trans_lt ((frontier_bound _ 0 1 r W zero_lt_one hr hEs
      (fun w hw => (hBranch w hw).2) z hz).trans_lt hW)
  have hDisk := disk_analyticOnNhd hc hQ hT hRad hA hWre (fun z hz => lower_ne (hWre z hz))
  have hDiskS := disk_analyticOnNhd hc hQ hTs hRadS hBs hWsre (fun z hz => lower_ne (hWsre z hz))
  have hD : AnalyticOnNhd ℂ
      (fun z => diskC c (Q z) (T z) * diskC c (Q z) (-T z)) (ellipse 0 1 r) :=
    fun z hz => (hDisk z hz).mul (hDiskS z hz)
  refine ⟨hDisk, hDiskS, KYNativeZEllipseDensityAnalytic.density_analytic hc hQ hT hRad hA hB hWre hWsre ?_⟩
  intro z hz
  exact (frontier_bound _ 0 1 r X zero_lt_one hr hD hProduct z hz).trans_lt hX

theorem analytic_of_frontier {r c W X : ℝ} {Q T : ℂ → ℂ}
    (hr : 1 < r) (hc : 0 < c) (hW : W < 1) (hX : X < 1)
    (hQ : AnalyticOnNhd ℂ Q (ellipse 0 1 r))
    (hT : AnalyticOnNhd ℂ T (ellipse 0 1 r))
    (hRad : ∀ z ∈ ellipse 0 1 r, 0 < (radicand (Q z) (T z)).re)
    (hA : ∀ z ∈ ellipse 0 1 r, 0 < (1 + I * T z).re)
    (hB : ∀ z ∈ ellipse 0 1 r, 0 < (1 - I * T z).re)
    (hBranch : ∀ z ∈ frontier (ellipse 0 1 r),
      ‖branchC (Q z) (T z) ^ 4‖ ≤ W ∧ ‖branchC (Q z) (-T z) ^ 4‖ ≤ W)
    (hProduct : ∀ z ∈ frontier (ellipse 0 1 r),
      ‖diskC c (Q z) (T z) * diskC c (Q z) (-T z)‖ ≤ X) :
    AnalyticOnNhd ℂ (fun z => densityC c (Q z) (T z)) (ellipse 0 1 r) :=
  (disks_and_density_analytic hr hc hW hX hQ hT hRad hA hB hBranch hProduct).2.2

theorem q_slice_analytic {c t W X : ℝ} (hc : 0 < c) (ht : t ∈ Icc (0 : ℝ) 1)
    (hW : W < 1) (hX : X < 1)
    (hBranch : ∀ q ∈ frontier (ellipse 0 1 2),
      ‖branchC q t ^ 4‖ ≤ W ∧ ‖branchC q (-(t : ℂ)) ^ 4‖ ≤ W)
    (hProduct : ∀ q ∈ frontier (ellipse 0 1 2),
      ‖diskC c q t * diskC c q (-(t : ℂ))‖ ≤ X) :
    AnalyticOnNhd ℂ (fun q => densityC c q t) (ellipse 0 1 2) := by
  have hRad (q : ℂ) (hq : q ∈ ellipse 0 1 2) : 0 < (radicand q t).re :=
    (by norm_num : (0 : ℝ) < 175 / 256).trans_le (KYNativeZEllipseRadicands.q_slice_radicand hq ht)
  have hA : 0 < (1 + I * (t : ℂ)).re := by simp [mul_re]
  have hB : 0 < (1 - I * (t : ℂ)).re := by simp [mul_re]
  exact analytic_of_frontier (Q := id) (T := fun _ => (t : ℂ)) (by norm_num) hc hW hX
    (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_const) hRad
    (fun _ _ => hA) (fun _ _ => hB) hBranch hProduct

theorem t_slice_analytic {c q W X : ℝ} (hc : 0 < c) (hW : W < 1) (hX : X < 1)
    (hBranch : ∀ t ∈ frontier (ellipse 0 1 3),
      ‖branchC q t ^ 4‖ ≤ W ∧ ‖branchC q (-t) ^ 4‖ ≤ W)
    (hProduct : ∀ t ∈ frontier (ellipse 0 1 3),
      ‖diskC c q t * diskC c q (-t)‖ ≤ X) :
    AnalyticOnNhd ℂ (fun t => densityC c q t) (ellipse 0 1 3) := by
  have hRad (t : ℂ) (ht : t ∈ ellipse 0 1 3) : 0 < (radicand q t).re :=
    zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q ht)
  exact analytic_of_frontier (Q := fun _ => (q : ℂ)) (T := id) (by norm_num) hc hW hX
    (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_id) hRad
    (fun _ ht => (KYNativeZEllipseRadicands.t_slice_root_args ht).1)
    (fun _ ht => (KYNativeZEllipseRadicands.t_slice_root_args ht).2) hBranch hProduct

end Bolza.KYBall.KYNativeZEllipseDensitySlice

#print axioms Bolza.KYBall.KYNativeZEllipseDensitySlice.disks_and_density_analytic
#print axioms Bolza.KYBall.KYNativeZEllipseDensitySlice.analytic_of_frontier
#print axioms Bolza.KYBall.KYNativeZEllipseDensitySlice.q_slice_analytic
#print axioms Bolza.KYBall.KYNativeZEllipseDensitySlice.t_slice_analytic
