/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierJetCheck
import Bolza.KYBall.KYNativeZFrontierPartition
import Bolza.KYBall.KYNativeZEllipseArcBox

/-! Read a checked box on either of the two upper ellipses. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierCell

open Set S33PsiIntervalArithmetic
open KYNativeZFrontierPartition (coordinates)
open KYNativeZFrontierJetCheck (Limits arcBox realBox check)
open KYNativeZEllipseArc (arc)

def checkCell (isTEllipse positive : Bool) (L : Limits) (cell : Box) : Bool :=
  let U := cell 0
  let V := cell 1
  decide (0 ≤ U.lo ∧ U.hi ≤ 1) &&
    if isTEllipse then check (realBox V.lo V.hi) (arcBox 3 positive U.lo U.hi) L
    else check (arcBox 2 positive U.lo U.hi) (realBox V.lo V.hi) L

theorem checked_cell {positive : Bool} {L : Limits} {b : Box} {u v : ℝ}
    (h : b.Contains (coordinates u v)) :
    (checkCell false positive L b = true →
      ∃ Q T, Q.Contains (arc 2 positive u) ∧ T.Contains (v : ℂ) ∧ check Q T L = true) ∧
    (checkCell true positive L b = true →
      ∃ Q T, Q.Contains (v : ℂ) ∧ T.Contains (arc 3 positive u) ∧ check Q T L = true) := by
  have hU : (b 0).Contains u := h 0
  have hV : (b 1).Contains v := h 1
  have hArc {rho : ℚ} (hr : 1 < (rho : ℝ)) (hLo : 0 ≤ (b 0).lo) (hHi : (b 0).hi ≤ 1) :
      (arcBox rho positive (b 0).lo (b 0).hi).Contains (arc rho positive u) := by
    exact KYNativeZEllipseArcBox.contains_arc hr (by exact_mod_cast hLo)
      (by exact_mod_cast hHi) positive hU
  have hReal : (realBox (b 1).lo (b 1).hi).Contains (v : ℂ) :=
    KYNativeZEllipseArcBox.contains_real hV
  constructor
  · intro hCheck
    simp only [checkCell, Bool.false_eq_true, ite_false, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    exact ⟨_, _, hArc (by norm_num) hCheck.1.1 hCheck.1.2, hReal, hCheck.2⟩
  · intro hCheck
    simp only [checkCell, ite_true, Bool.and_eq_true, decide_eq_true_eq] at hCheck
    exact ⟨_, _, hReal, hArc (by norm_num) hCheck.1.1 hCheck.1.2, hCheck.2⟩

end Bolza.KYBall.KYNativeZFrontierCell

#print axioms Bolza.KYBall.KYNativeZFrontierCell.checked_cell
