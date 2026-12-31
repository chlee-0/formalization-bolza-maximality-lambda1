/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZEllipseDerivativeBox
import Bolza.KYBall.KYNativeZEllipseSeriesBox
import Bolza.S33PsiCenteredFrontierJetUnary

/-! Centered jets for the two Euler functions in the KY disk formula. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseEulerJet

open S33PsiRoundedComplex (ComplexBox)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetUnary (unary valid_unary)
open S33PsiCenteredCartesian (norm_le_of_box_cap)
open KYInverseSchwarzRows (lowerEuler upperEuler)

def lower (r : ℚ) (S T : ComplexBox) (A : Jet) : Jet :=
  unary S T A (KYNativeZEllipseSeriesBox.lowerBox A.value r)
    (KYNativeZEllipseSeriesBox.lowerBox A.center r)
    (KYNativeZEllipseDerivativeBox.lowerBox A.value r)

def upper (r : ℚ) (S T : ComplexBox) (A : Jet) : Jet :=
  unary S T A (KYNativeZEllipseSeriesBox.upperBox A.value r)
    (KYNativeZEllipseSeriesBox.upperBox A.center r)
    (KYNativeZEllipseDerivativeBox.upperBox A.value r)

theorem valid_lower {r : ℚ} {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hf : Valid S T f A) (hr₀ : 0 ≤ r) (hr : r < 1)
    (hV : A.value.normSq.hi ≤ r ^ 2) (hC : A.center.normSq.hi ≤ r ^ 2) :
    Valid S T (fun q t => lowerEuler (f q t)) (lower r S T A) := by
  have hrReal : (r : ℝ) < 1 := by exact_mod_cast hr
  unfold lower
  exact valid_unary hf
    (fun _ hz => KYNativeZEllipseSeriesBox.lower_contains hz
      (norm_le_of_box_cap hz r hr₀ hV) hrReal)
    (fun _ hz => KYNativeZEllipseSeriesBox.lower_contains hz
      (norm_le_of_box_cap hz r hr₀ hC) hrReal)
    (fun _ hz => KYNativeZEllipseDerivativeBox.lower_derivative_contains hz
      (norm_le_of_box_cap hz r hr₀ hV) hrReal)

theorem valid_upper {r : ℚ} {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hf : Valid S T f A) (hr₀ : 0 ≤ r) (hr : r < 1)
    (hV : A.value.normSq.hi ≤ r ^ 2) (hC : A.center.normSq.hi ≤ r ^ 2) :
    Valid S T (fun q t => upperEuler (f q t)) (upper r S T A) := by
  have hrReal : (r : ℝ) < 1 := by exact_mod_cast hr
  unfold upper
  exact valid_unary hf
    (fun _ hz => KYNativeZEllipseSeriesBox.upper_contains hz
      (norm_le_of_box_cap hz r hr₀ hV) hrReal)
    (fun _ hz => KYNativeZEllipseSeriesBox.upper_contains hz
      (norm_le_of_box_cap hz r hr₀ hC) hrReal)
    (fun _ hz => KYNativeZEllipseDerivativeBox.upper_derivative_contains hz
      (norm_le_of_box_cap hz r hr₀ hV) hrReal)

end Bolza.KYBall.KYNativeZEllipseEulerJet

#print axioms Bolza.KYBall.KYNativeZEllipseEulerJet.valid_lower
#print axioms Bolza.KYBall.KYNativeZEllipseEulerJet.valid_upper
