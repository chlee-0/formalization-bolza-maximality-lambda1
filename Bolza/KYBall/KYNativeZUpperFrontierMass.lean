/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierMassBound
import Bolza.KYBall.KYNativeZFrontierPositiveQ
import Bolza.KYBall.KYNativeZFrontierNegativeQ
import Bolza.KYBall.KYNativeZFrontierLowerT
import Bolza.KYBall.KYNativeZFrontierUpperT
import Bolza.KYBall.KYNativeZEllipseRadicands
import Bolza.ThinPartEllipseCorrection

/-! The checked mass budgets on the upper frontiers of both quadrature slices. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZUpperFrontierMass

open Set
open ThinPartEllipseDomain (ellipse)
open KYNativeZEllipseDisk (radicand diskC)
open KYNativeZMassTrialCaps (Caps)
open KYNativeZEllipseArc (upper_frontier_arc)
open KYNativeZSliceArithmetic (qBudget tBudget)
open KYNativeZMassComplex (massC)
open KYNativeZFrontierMassBound (qPlus_mass qMinus_mass tLower_mass tUpper_mass
  qPlus_trial qMinus_trial tLower_trial tUpper_trial)

theorem q_slice {c t : ℝ} {q : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ frontier (ellipse 0 1 2)) (hIm : 0 ≤ q.im) :
    ‖massC c q t‖ ≤ (qBudget 1 : ℝ) ∧
      Caps (1 / 5) (49 / 50) (79 / 100) (diskC c q t) (diskC c q (-t)) := by
  have hqFilled : q ∈ ellipse 0 1 2 := by
    rw [← (ThinPartEllipseCorrection.ellipse_closed 0 1 2 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure hq
  have hRad : 0 < (radicand q t).re :=
    (by norm_num : (0 : ℝ) < 175 / 256).trans_le
      (KYNativeZEllipseRadicands.q_slice_radicand hqFilled ht)
  obtain ⟨side, u, hu, rfl⟩ := upper_frontier_arc (by norm_num : (1 : ℝ) < 2) hq hIm
  cases side
  · have hCell := KYNativeZFrontierNegativeQ.checked_upper_arc hu ht
    exact ⟨qMinus_mass hc hRad hCell, qMinus_trial hc hRad hCell⟩
  · have hCell := KYNativeZFrontierPositiveQ.checked_upper_arc hu ht
    exact ⟨qPlus_mass hc hRad hCell, qPlus_trial hc hRad hCell⟩

theorem t_slice {c q : ℝ} {t : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ frontier (ellipse 0 1 3)) (hIm : 0 ≤ t.im) :
    ‖massC c q t‖ ≤ (tBudget 1 : ℝ) ∧
      Caps (19 / 100) (49 / 50) (4 / 5) (diskC c q t) (diskC c q (-t)) := by
  have htFilled : t ∈ ellipse 0 1 3 := by
    rw [← (ThinPartEllipseCorrection.ellipse_closed 0 1 3 (by norm_num) (by norm_num)).closure_eq]
    exact frontier_subset_closure ht
  have hRad : 0 < (radicand q t).re :=
    zero_lt_one.trans_le (KYNativeZEllipseRadicands.t_slice_radicand q htFilled)
  obtain ⟨side, u, hu, rfl⟩ := upper_frontier_arc (by norm_num : (1 : ℝ) < 3) ht hIm
  by_cases h : q ≤ 1 / 2
  · have hCell := KYNativeZFrontierLowerT.checked_upper_arc side hu ⟨hq.1, h⟩
    exact ⟨tLower_mass hc hRad hCell, tLower_trial hc hRad hCell⟩
  · have hCell := KYNativeZFrontierUpperT.checked_upper_arc side hu ⟨le_of_not_ge h, hq.2⟩
    exact ⟨tUpper_mass hc hRad hCell, tUpper_trial hc hRad hCell⟩

end Bolza.KYBall.KYNativeZUpperFrontierMass

#print axioms Bolza.KYBall.KYNativeZUpperFrontierMass.q_slice
#print axioms Bolza.KYBall.KYNativeZUpperFrontierMass.t_slice
