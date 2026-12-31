/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZEllipseDensity
import Bolza.NativeChamberSchwarzEulerNonzero

/-! Holomorphy of the normalized complex density on a covered slice. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseDensityAnalytic

open Complex Set
open KYNativeZEllipseDisk (root radicand branchC diskC branch_analyticOnNhd disk_analyticOnNhd)
open KYNativeZEllipseDensity (densityC)
open KYInverseSchwarzRows (lowerEuler)
open private analyticAt_root root_re_pos add_root_re_pos
  from Bolza.KYBall.KYNativeZEllipseDisk

private theorem lower_nonzero {w : ℂ} (hw : w.re < 1) : lowerEuler w ≠ 0 :=
  Complex.ne_zero_of_re_pos (NativeChamberSchwarzEulerNonzero.euler_re_pos (1 / 8) (1 / 4) (7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) w hw)

theorem density_analytic {S : Set ℂ} {Q T : ℂ → ℂ} {c : ℝ} (hc : 0 < c)
    (hQ : AnalyticOnNhd ℂ Q S) (hT : AnalyticOnNhd ℂ T S)
    (hRad : ∀ z ∈ S, 0 < (radicand (Q z) (T z)).re)
    (hA : ∀ z ∈ S, 0 < (1 + I * T z).re)
    (hB : ∀ z ∈ S, 0 < (1 - I * T z).re)
    (hW : ∀ z ∈ S, (branchC (Q z) (T z) ^ 4).re < 1)
    (hWs : ∀ z ∈ S, (branchC (Q z) (-(T z)) ^ 4).re < 1)
    (hX : ∀ z ∈ S, ‖diskC c (Q z) (T z) * diskC c (Q z) (-(T z))‖ < 1) :
    AnalyticOnNhd ℂ (fun z => densityC c (Q z) (T z)) S := by
  have hTs : AnalyticOnNhd ℂ (fun z => -T z) S := fun z hz => (hT z hz).neg
  have hRadS : ∀ z ∈ S, 0 < (radicand (Q z) (-T z)).re := by
    intro z hz
    simpa only [radicand, neg_sq] using hRad z hz
  have hBs : ∀ z ∈ S, 0 < (1 + I * -T z).re := by
    intro z hz
    simpa only [mul_neg, ← sub_eq_add_neg] using hB z hz
  have hDisk := disk_analyticOnNhd hc hQ hT hRad hA hW (fun z hz => lower_nonzero (hW z hz))
  have hDiskS := disk_analyticOnNhd hc hQ hTs hRadS hBs hWs (fun z hz => lower_nonzero (hWs z hz))
  intro z hz
  let W := fun w => branchC (Q w) (T w) ^ 4
  let Ws := fun w => branchC (Q w) (-T w) ^ 4
  let X := fun w => diskC c (Q w) (T w) * diskC c (Q w) (-T w)
  have hNArg : AnalyticAt ℂ (fun w => radicand (Q w) (T w)) z := by
    unfold radicand
    exact analyticAt_const.add (((hQ z hz).pow 4).mul (analyticAt_const.add ((hT z hz).pow 2)))
  have hN := analyticAt_root hNArg (hRad z hz)
  have hRA := analyticAt_root (analyticAt_const.add (analyticAt_const.mul (hT z hz))) (hA z hz)
  have hRB := analyticAt_root (analyticAt_const.sub (analyticAt_const.mul (hT z hz))) (hB z hz)
  have hAw : AnalyticAt ℂ W z := ((branch_analyticOnNhd hQ hT hRad) z hz).pow 4
  have hAws : AnalyticAt ℂ Ws z := ((branch_analyticOnNhd hQ hTs hRadS) z hz).pow 4
  have hCut : 0 < (1 - W z).re := by simpa only [sub_re, one_re] using sub_pos.mpr (hW z hz)
  have hCutS : 0 < (1 - Ws z).re := by simpa only [sub_re, one_re] using sub_pos.mpr (hWs z hz)
  have hRW := analyticAt_root (analyticAt_const.sub hAw) hCut
  have hRWs := analyticAt_root (analyticAt_const.sub hAws) hCutS
  have hLower (w : ℂ) (hw : w.re < 1) : AnalyticAt ℂ lowerEuler w :=
    ThinPartVertexEulerIntegral.euler_analytic_halfplane (1 / 8) (1 / 4) (7 / 8)
      (by norm_num) (by norm_num) (by norm_num) w hw
  have hXan : AnalyticAt ℂ X z := (hDisk z hz).mul (hDiskS z hz)
  have hXNe : 1 - X z ≠ 0 := by
    intro h
    have h' : X z = 1 := (sub_eq_zero.mp h).symm
    have hv : ‖X z‖ < 1 := hX z hz
    simp only [h', norm_one, lt_irrefl] at hv
  have hHW : AnalyticAt ℂ (fun w => lowerEuler (W w)) z :=
    (hLower (W z) (hW z hz)).comp hAw
  have hHWs : AnalyticAt ℂ (fun w => lowerEuler (Ws w)) z :=
    (hLower (Ws z) (hWs z hz)).comp hAws
  have hMinus : AnalyticAt ℂ (fun w => 1 - X w) z := analyticAt_const.sub hXan
  have hG := (hHW.mul hHWs).mul hMinus
  have hGNe := mul_ne_zero (mul_ne_zero (lower_nonzero (hW z hz)) (lower_nonzero (hWs z hz))) hXNe
  unfold densityC
  dsimp only
  have hNum : AnalyticAt ℂ (fun w => (192 : ℂ) * Q w) z := analyticAt_const.mul (hQ z hz)
  apply hNum.div
  · exact (((((analyticAt_const.mul (hRA.mul hRB)).mul hN).mul
      (analyticAt_const.add hN)).mul (hRW.mul hRWs)).mul (hG.pow 2))
  · exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (ofReal_ne_zero.mpr hc.ne')
              (mul_ne_zero (Complex.ne_zero_of_re_pos (root_re_pos (hA z hz)))
                (Complex.ne_zero_of_re_pos (root_re_pos (hB z hz)))))
            (Complex.ne_zero_of_re_pos (root_re_pos (hRad z hz))))
          (Complex.ne_zero_of_re_pos (add_root_re_pos (hRad z hz))))
        (mul_ne_zero (Complex.ne_zero_of_re_pos (root_re_pos hCut)) (Complex.ne_zero_of_re_pos (root_re_pos hCutS))))
      (pow_ne_zero 2 hGNe)

end Bolza.KYBall.KYNativeZEllipseDensityAnalytic

#print axioms Bolza.KYBall.KYNativeZEllipseDensityAnalytic.density_analytic
