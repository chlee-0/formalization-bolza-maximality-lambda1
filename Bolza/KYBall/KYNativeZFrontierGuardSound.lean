/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierJetCheck
import Bolza.KYBall.KYNativeZEllipseRootJet

/-! Soundness of the guards used in the actual frontier evaluator. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierGuardSound

open S33PsiRoundedComplex (ComplexBox SqrtChecked)
open S33PsiCenteredFrontierJet (Jet Valid)
open KYInverseSchwarzRows (lowerEuler upperEuler)
open private sqrtOK rootOK rootDivisor root nonzero eulerOK
  from Bolza.KYBall.KYNativeZFrontierJetCheck

theorem valid_root_of_check {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hf : Valid S T f A) (h : rootOK A = true) :
    Valid S T (fun q t => KYNativeZEllipseDisk.root (f q t)) (root S T A) := by
  simp only [rootOK, Bool.and_eq_true] at h
  have hValue : A.value.RootChecked := by
    simpa only [sqrtOK, ComplexBox.RootChecked, decide_eq_true_eq, and_assoc] using h.1.1
  have hCenter : A.center.RootChecked := by
    simpa only [sqrtOK, ComplexBox.RootChecked, decide_eq_true_eq, and_assoc] using h.1.2
  have hDen : 0 < (KYNativeZEllipseRootJet.divisor A.value).normSq.lo :=
    of_decide_eq_true h.2
  exact KYNativeZEllipseRootJet.valid_root hf hValue hCenter hDen

theorem valid_inv_of_check {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hf : Valid S T f A) (h : nonzero A = true) :
    Valid S T (fun q t => (f q t)⁻¹) (KYNativeZEllipseInvJet.inv S T A) := by
  simp only [nonzero, Bool.and_eq_true, decide_eq_true_eq] at h
  exact KYNativeZEllipseInvJet.valid_inv hf h.1 h.2

theorem valid_euler_of_check {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    {r : ℚ} (hr₀ : 0 ≤ r) (hr : r < 1) (hf : Valid S T f A) (h : eulerOK r A = true) :
    Valid S T (fun q t => lowerEuler (f q t)) (KYNativeZEllipseEulerJet.lower r S T A) ∧
    Valid S T (fun q t => upperEuler (f q t)) (KYNativeZEllipseEulerJet.upper r S T A) := by
  simp only [eulerOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨KYNativeZEllipseEulerJet.valid_lower hf hr₀ hr h.1 h.2,
    KYNativeZEllipseEulerJet.valid_upper hf hr₀ hr h.1 h.2⟩

end Bolza.KYBall.KYNativeZFrontierGuardSound

#print axioms Bolza.KYBall.KYNativeZFrontierGuardSound.valid_root_of_check
#print axioms Bolza.KYBall.KYNativeZFrontierGuardSound.valid_inv_of_check
#print axioms Bolza.KYBall.KYNativeZFrontierGuardSound.valid_euler_of_check
