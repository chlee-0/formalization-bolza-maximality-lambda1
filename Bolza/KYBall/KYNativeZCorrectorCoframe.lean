/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZDerivativeTrace

/-! The disk coframe product rule used by the KY corrector energy. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZCorrectorCoframe

open Complex
open KleinDiskCoframe (fullCoframe)

/-- The full derivative of the difference of two trial squares in the
same disk coframe as the trial columns. -/
theorem fullCoframe_sq_sub_sq {f g : ℂ → ℝ} {z : ℂ}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) :
    fullCoframe (fun u => f u ^ 2 - g u ^ 2) z =
      2 * (f z : ℂ) * fullCoframe f z - 2 * (g z : ℂ) * fullCoframe g z := by
  have h := ((hf.hasFDerivAt.mul hf.hasFDerivAt).sub
    (hg.hasFDerivAt.mul hg.hasFDerivAt)).fderiv
  have hDiff (v : ℂ) :
      fderiv ℝ (fun u => f u ^ 2 - g u ^ 2) z v =
        2 * f z * fderiv ℝ f z v - 2 * g z * fderiv ℝ g z v := by
    change fderiv ℝ (fun u => f u ^ 2 - g u ^ 2) z v = _
    have hFun : (fun u => f u ^ 2 - g u ^ 2) = f * f - g * g := by
      funext u
      simp only [pow_two, Pi.sub_apply, Pi.mul_apply]
    rw [hFun, h]
    simp only [IsSubApply.sub_apply, IsAddApply.add_apply,
      IsSMulApply.smul_apply, smul_eq_mul]
    ring
  unfold fullCoframe
  rw [hDiff, hDiff]
  push_cast
  ring

end Bolza.KYBall.KYNativeZCorrectorCoframe

#print axioms Bolza.KYBall.KYNativeZCorrectorCoframe.fullCoframe_sq_sub_sq
