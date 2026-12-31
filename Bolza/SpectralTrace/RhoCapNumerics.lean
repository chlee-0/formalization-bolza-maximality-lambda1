/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapFormulaKernel
import Bolza.SpectralTrace.RhoCapKernelBound
import Bolza.SpectralTrace.LineTestSpline

/-! The identity estimate and the positive half-line mass bound the rho cap. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoCapNumerics

open MeasureTheory Set
open ConvolutionLineTest (lineTest lineTest_nonneg lineTest_eq_zero)
open ConvolutionLineTestSmooth (lineTest_contDiff)
open RhoCapKernel
open RhoCapKernelBound

private theorem integrableOn_lineTest : IntegrableOn lineTest (Ioi 0) := by
  apply Integrable.integrableOn
  refine lineTest_contDiff.continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(6 / 5 : ℝ)) (b := 6 / 5)) ?_)
  intro x hx
  change lineTest x ≠ 0 at hx
  exact abs_le.mp (le_of_not_gt fun h => hx (lineTest_eq_zero h))

private theorem integrableOn_elliptic : IntegrableOn (fun x => lineTest x * rhoKernel x) (Ioi 0) := by
  have h {α : ℝ} (hα : α < 1) :
      IntegrableOn (fun x => lineTest x * kα α x) (Ioi 0) :=
    SigmaCapFormulaKernel.integrableOn_lineTest_mul_cosh_div hα
  have hp := h sqrt_two_half_lt_one
  have hn := h (α := -(Real.sqrt 2 / 2)) (by linarith [Real.sqrt_nonneg 2])
  have hz := h (α := 0) (by norm_num)
  have hm := h (α := -1) (by norm_num)
  refine Integrable.congr ((((hp.add hn).sub hz).const_mul (1 / 4)).sub (hm.const_mul (1 / 8))) ?_
  exact Filter.Eventually.of_forall fun x => by dsimp [rhoKernel]; ring

theorem elliptic_bound :
    (∫ x in Ioi (0 : ℝ), lineTest x * rhoKernel x) ≤ 11 / 32 := by
  have hmass : (∫ x in Ioi (0 : ℝ), lineTest x) = 1 / 2 := by
    rw [LineTestSpline.lineTest_eq_spline, SigmaCapNumericsMass.integral_spline_Ioi]
  calc
    _ ≤ ∫ x in Ioi (0 : ℝ), (11 / 16 : ℝ) * lineTest x := by
      apply setIntegral_mono_on integrableOn_elliptic (integrableOn_lineTest.const_mul _) measurableSet_Ioi
      intro x _
      have hk : rhoKernel x ≤ (11 / 16 : ℝ) :=
        (rhoKernel_le x).trans (by simpa only [mul_one] using
          mul_le_mul_of_nonneg_left (k_zero_le_one x) (by norm_num : (0 : ℝ) ≤ 11 / 16))
      simpa only [mul_comm (lineTest x) (11 / 16)] using
        mul_le_mul_of_nonneg_left hk (lineTest_nonneg x)
    _ = _ := by rw [integral_const_mul, hmass]; norm_num

theorem cap_numeric :
    -(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv lineTest x / Real.sinh (x / 2)) +
      (∫ x in Ioi (0 : ℝ), lineTest x * rhoKernel x) < 379 / 288 := by
  have hid := SigmaCapNumerics.identity_bound
  rw [← LineTestSpline.lineTest_eq_spline] at hid
  linarith only [hid, elliptic_bound]

end Bolza.SpectralTrace.RhoCapNumerics
