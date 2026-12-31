/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZSliceCoefficientSound
import Bolza.KYBall.KYNativeZSlicePolynomialIdentity
import Bolza.KYBall.KYNativeZMassComplexTrial

/-! The computed absolute coefficient sum bounds the actual complex trial polynomial. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSlicePolynomialBound

open KYNativeZSliceArithmetic (recentered coefficientSum)
open KYNativeZSlicePolynomialIdentity (eval eval_recentered)
open KYNativeZMassComplexTrial (polynomialC)

theorem norm_polynomial_le (centre : ℚ) {s w : ℂ} {Y W : ℚ}
    (hy : ‖s - (centre : ℂ)‖ ≤ (Y : ℝ)) (hw : ‖w‖ ≤ (W : ℝ)) :
    ‖polynomialC s w‖ ≤ (coefficientSum (recentered centre) Y W false false : ℝ) := by
  have hEval : eval (recentered centre) (s - (centre : ℂ)) w = polynomialC s w :=
    eval_recentered centre s w
  rw [← hEval]
  exact KYNativeZSliceCoefficientSound.norm_eval_le (recentered centre) hy hw

end Bolza.KYBall.KYNativeZSlicePolynomialBound

#print axioms Bolza.KYBall.KYNativeZSlicePolynomialBound.norm_polynomial_le
