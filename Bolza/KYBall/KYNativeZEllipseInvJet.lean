/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.S33PsiCenteredFrontierJetUnary
import Bolza.S33PsiCenteredFrontierJetInputs
import Bolza.S33PsiPrecisionComplex
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Centered reciprocal rule used by the KY frontier evaluation. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseInvJet

open S33PsiRoundedComplex (ComplexBox)
open S33PsiPrecisionComplex (negate contains_negate)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetInputs (realConstant contains_realConstant)
open S33PsiCenteredFrontierJetUnary (unary valid_unary)

private def reciprocal (B : ComplexBox) : ComplexBox :=
  (realConstant 1).div B

def inv (S T : ComplexBox) (A : Jet) : Jet :=
  unary S T A (reciprocal A.value) (reciprocal A.center)
    (negate (reciprocal A.value).square)

private theorem contains_reciprocal {B : ComplexBox} {z : ℂ} (hz : B.Contains z)
    (hB : 0 < B.normSq.lo) : (reciprocal B).Contains z⁻¹ := by
  have h := ComplexBox.contains_div (contains_realConstant 1) hz hB
  simpa only [reciprocal, Rat.cast_one, one_div] using h

theorem valid_inv {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (hf : Valid S T f A) (hV : 0 < A.value.normSq.lo) (hC : 0 < A.center.normSq.lo) :
    Valid S T (fun q t => (f q t)⁻¹) (inv S T A) := by
  unfold inv
  refine valid_unary hf (fun _ hz => contains_reciprocal hz hV)
    (fun _ hz => contains_reciprocal hz hC) ?_
  intro z hz
  have hPos : 0 < (A.value.normSq.lo : ℝ) := by exact_mod_cast hV
  have hNe : z ≠ 0 := Complex.normSq_pos.mp
    (hPos.trans_le (ComplexBox.contains_normSq hz).1)
  have hd : HasDerivAt (fun w : ℂ => w⁻¹) (-(z⁻¹ ^ 2)) z := by
    simpa only [inv_pow] using hasDerivAt_inv hNe
  exact ⟨_, hd, contains_negate
    (ComplexBox.contains_square (contains_reciprocal hz hV))⟩

end Bolza.KYBall.KYNativeZEllipseInvJet

#print axioms Bolza.KYBall.KYNativeZEllipseInvJet.valid_inv
