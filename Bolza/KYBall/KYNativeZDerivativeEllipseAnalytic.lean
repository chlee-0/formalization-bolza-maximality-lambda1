/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZDerivativeRowAnalytic
import Bolza.KYBall.KYNativeZDerivativeChart
import Bolza.KYBall.KYNativeZNineFieldAnalytic

/-! The certified branch, product and shift bounds suffice for analyticity
of the four derivative rows on the filled ellipses. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeEllipseAnalytic

open Complex Set
open ThinPartEllipseDomain (ellipse)
open ThinPartEllipseCorrection (frontier_bound)
open KYNativeZEllipseDisk (radicand branchC diskC branch_analyticOnNhd)
open KYNativeZEllipseDensity (densityC)
open KYNativeZDerivativeChart (sg ru2 q1 alpha)
open KYNativeZDerivativeRows (columnX columnY columnZ)
open KYNativeZDerivativeRowAnalytic (AnalyticColumn)
open KYNativeZMassTrialCaps (Caps)
open KYNativeZMassComplex (turnPartner)
open KYNativeZMassAnalytic (shift disk_norm_le_of_klein)
open KYNativeZMassComplexTrial (klein)
open KYInverseSchwarzRows (lowerEuler)
open Bolza.Ac0060KyNineIntegrands (fieldFactor)
open private turn from Bolza.KYBall.KYNativeZMassSum
open private q_branches t_branches q_trial t_trial from Bolza.KYBall.KYNativeZMassSliceCertified
open private lower_analytic from Bolza.Ac0060KyNineIntegrands.Analytic

structure RowsAnalytic (s : Set ℂ) (c : ℝ) (Q T : ℂ → ℂ) : Prop where
  sg : AnalyticOnNhd ℂ (fun u => sg c (Q u) (T u)) s
  ru2 : AnalyticOnNhd ℂ (fun u => ru2 c (Q u) (T u)) s
  q1 : AnalyticOnNhd ℂ (fun u => q1 c (Q u) (T u)) s
  alpha : AnalyticOnNhd ℂ (fun u => alpha c (Q u) (T u)) s

private theorem columns_of_frontier {r X K Y : ℝ} {z w : ℂ → ℂ}
    (hr : 1 < r) (hX : X < 1) (hX₀ : 0 ≤ X) (hXY : X + Y < 1)
    (hK : K * (1 + X) / 2 < 1)
    (hz : AnalyticOnNhd ℂ z (ellipse 0 1 r)) (hw : AnalyticOnNhd ℂ w (ellipse 0 1 r))
    (hTrial : ∀ v ∈ frontier (ellipse 0 1 r), Caps X K Y (z v) (w v))
    (u : ℂ) (hu : u ∈ ellipse 0 1 r) :
    AnalyticColumn (fun v => columnX (z v) (w v)) u ∧
    AnalyticColumn (fun v => columnY (z v) (w v)) u ∧
    AnalyticColumn (fun v => columnZ (z v) (w v)) u := by
  have hFrZ (v : ℂ) (hv : v ∈ frontier (ellipse 0 1 r)) : ‖z v‖ ≤ K * (1 + X) / 2 :=
    disk_norm_le_of_klein hX₀ hX (hTrial v hv).1 (hTrial v hv).2.1
  have hFrW (v : ℂ) (hv : v ∈ frontier (ellipse 0 1 r)) : ‖w v‖ ≤ K * (1 + X) / 2 := by
    have hProd : ‖w v * z v‖ ≤ X := by
      rw [mul_comm (w v) (z v)]
      exact (hTrial v hv).1
    exact disk_norm_le_of_klein hX₀ hX hProd (hTrial v hv).2.2.1
  have hZ : ‖z u‖ < 1 :=
    (frontier_bound z 0 1 r _ zero_lt_one hr hz hFrZ u hu).trans_lt hK
  have hW : ‖w u‖ < 1 :=
    (frontier_bound w 0 1 r _ zero_lt_one hr hw hFrW u hu).trans_lt hK
  have hP : ‖z u * w u‖ ≤ X := frontier_bound (fun v => z v * w v) 0 1 r X zero_lt_one hr
    (fun v hv => (hz v hv).mul (hw v hv)) (fun v hv => (hTrial v hv).1) u hu
  have hShiftX : ‖shift (z u) (w u)‖ ≤ Y :=
    frontier_bound (fun v => shift (z v) (w v)) 0 1 r Y zero_lt_one hr
      (fun v hv => analyticAt_const.mul ((hz v hv).add (hw v hv)))
      (fun v hv => (hTrial v hv).2.2.2.1) u hu
  have hShiftY : ‖shift (turn (z u)) (turnPartner (w u))‖ ≤ Y :=
    frontier_bound (fun v => shift (turn (z v)) (turnPartner (w v))) 0 1 r Y zero_lt_one hr
      (fun v hv => analyticAt_const.mul
        ((analyticAt_const.mul (hz v hv)).add (analyticAt_const.mul (hw v hv))))
      (fun v hv => (hTrial v hv).2.2.2.2) u hu
  exact KYNativeZDerivativeRowAnalytic.actual_columns
    (hz u hu) (hw u hu) hZ hW (hP.trans_lt hX)
    ((add_le_add hP hShiftX).trans_lt hXY) ((add_le_add hP hShiftY).trans_lt hXY)

set_option maxHeartbeats 1500000 in
theorem derivative_rows_of_frontier {r c W X K Y : ℝ} {Q T : ℂ → ℂ}
    (hr : 1 < r) (hc : 0 < c) (hW : W < 1) (hX : X < 1) (hX₀ : 0 ≤ X)
    (hXY : X + Y < 1) (hK : K * (1 + X) / 2 < 1)
    (hQ : AnalyticOnNhd ℂ Q (ellipse 0 1 r)) (hT : AnalyticOnNhd ℂ T (ellipse 0 1 r))
    (hRad : ∀ u ∈ ellipse 0 1 r, 0 < (radicand (Q u) (T u)).re)
    (hA : ∀ u ∈ ellipse 0 1 r, 0 < (1 + I * T u).re)
    (hB : ∀ u ∈ ellipse 0 1 r, 0 < (1 - I * T u).re)
    (hBranch : ∀ u ∈ frontier (ellipse 0 1 r),
      ‖branchC (Q u) (T u) ^ 4‖ ≤ W ∧ ‖branchC (Q u) (-T u) ^ 4‖ ≤ W)
    (hTrial : ∀ u ∈ frontier (ellipse 0 1 r),
      Caps X K Y (diskC c (Q u) (T u)) (diskC c (Q u) (-T u))) :
    RowsAnalytic (ellipse 0 1 r) c Q T := by
  let s := ellipse 0 1 r
  let z := fun u => diskC c (Q u) (T u)
  let w := fun u => diskC c (Q u) (-T u)
  let b := fun u => branchC (Q u) (T u)
  let bs := fun u => branchC (Q u) (-T u)
  obtain ⟨hz, hw, hJ⟩ := KYNativeZEllipseDensitySlice.disks_and_density_analytic
    hr hc hW hX hQ hT hRad hA hB hBranch (fun u hu => (hTrial u hu).1)
  have hTs : AnalyticOnNhd ℂ (fun u => -T u) s := fun u hu => (hT u hu).neg
  have hRadS (u : ℂ) (hu : u ∈ s) : 0 < (radicand (Q u) (-T u)).re := by
    simpa only [radicand, neg_sq] using hRad u hu
  have hb := branch_analyticOnNhd hQ hT hRad
  have hbs := branch_analyticOnNhd hQ hTs hRadS
  have hEach (u : ℂ) (hu : u ∈ s) :
      AnalyticAt ℂ (fun v => sg c (Q v) (T v)) u ∧
      AnalyticAt ℂ (fun v => ru2 c (Q v) (T v)) u ∧
      AnalyticAt ℂ (fun v => q1 c (Q v) (T v)) u ∧
      AnalyticAt ℂ (fun v => alpha c (Q v) (T v)) u := by
    have hB₁ : (b u ^ 4).re < 1 := (re_le_norm _).trans_lt
      ((frontier_bound (fun v => b v ^ 4) 0 1 r W zero_lt_one hr
        (fun v hv => (hb v hv).pow 4) (fun v hv => (hBranch v hv).1) u hu).trans_lt hW)
    have hB₂ : (bs u ^ 4).re < 1 := (re_le_norm _).trans_lt
      ((frontier_bound (fun v => bs v ^ 4) 0 1 r W zero_lt_one hr
        (fun v hv => (hbs v hv).pow 4) (fun v hv => (hBranch v hv).2) u hu).trans_lt hW)
    have hE : AnalyticAt ℂ (fun v => lowerEuler (b v ^ 4)) u :=
      (lower_analytic hB₁).comp (x := u) ((hb u hu).pow 4)
    have hEs : AnalyticAt ℂ (fun v => lowerEuler (bs v ^ 4)) u :=
      (lower_analytic hB₂).comp (x := u) ((hbs u hu).pow 4)
    have hf : AnalyticAt ℂ (fun v => fieldFactor c (Q v) (T v)) u :=
      ((analyticAt_const.sub ((hz u hu).mul (hw u hu))).pow 2).mul (hE.pow 4)
    have hfs : AnalyticAt ℂ (fun v => fieldFactor c (Q v) (-T v)) u := by
      simp only [fieldFactor, neg_neg]
      exact ((analyticAt_const.sub ((hw u hu).mul (hz u hu))).pow 2).mul (hEs.pow 4)
    obtain ⟨hCX, hCY, hCZ⟩ := columns_of_frontier hr hX hX₀ hXY hK hz hw hTrial u hu
    exact KYNativeZDerivativeRowAnalytic.rows_analyticAt (hJ u hu)
      (hb u hu) (hbs u hu) hf hfs hCX hCY hCZ
  exact ⟨fun u hu => (hEach u hu).1, fun u hu => (hEach u hu).2.1,
    fun u hu => (hEach u hu).2.2.1, fun u hu => (hEach u hu).2.2.2⟩

theorem q_rows {c t : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) :
    RowsAnalytic (ellipse 0 1 2) c id (fun _ => (t : ℂ)) := by
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 3125365948503 / 10^12).trans_le hc.1
  have hRad (q : ℂ) (hq : q ∈ ellipse 0 1 2) : 0 < (radicand q t).re :=
    (by norm_num : (0 : ℝ) < 175 / 256).trans_le (KYNativeZEllipseRadicands.q_slice_radicand hq ht)
  have hA : 0 < (1 + I * (t : ℂ)).re := by simp [mul_re]
  have hB : 0 < (1 - I * (t : ℂ)).re := by simp [mul_re]
  exact derivative_rows_of_frontier (W := 31 / 100) (X := 1 / 5) (K := 49 / 50) (Y := 79 / 100)
    (by norm_num) hc₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => analyticAt_id) (fun _ _ => analyticAt_const) hRad (fun _ _ => hA) (fun _ _ => hB)
    (fun _ hq => q_branches hc ht hq) (fun _ hq => q_trial hc ht hq)

theorem t_rows {c q : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) :
    RowsAnalytic (ellipse 0 1 3) c (fun _ => (q : ℂ)) id := by
  have hc₀ : 0 < c := (by norm_num : (0 : ℝ) < 3125365948503 / 10^12).trans_le hc.1
  have hRad (t : ℂ) (ht : t ∈ ellipse 0 1 3) : 0 < (radicand q t).re :=
    zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q ht)
  exact derivative_rows_of_frontier (W := 31 / 100) (X := 19 / 100) (K := 49 / 50) (Y := 4 / 5)
    (by norm_num) hc₀ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_id) hRad
    (fun _ ht => (KYNativeZEllipseRadicands.t_slice_root_args ht).1)
    (fun _ ht => (KYNativeZEllipseRadicands.t_slice_root_args ht).2)
    (fun _ ht => t_branches hc hq ht) (fun _ ht => t_trial hc hq ht)

end Bolza.KYBall.KYNativeZDerivativeEllipseAnalytic

#print axioms Bolza.KYBall.KYNativeZDerivativeEllipseAnalytic.derivative_rows_of_frontier
#print axioms Bolza.KYBall.KYNativeZDerivativeEllipseAnalytic.q_rows
#print axioms Bolza.KYBall.KYNativeZDerivativeEllipseAnalytic.t_rows
