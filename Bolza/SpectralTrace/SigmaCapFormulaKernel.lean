/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ConvolutionLineTestSmooth
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The compact line test makes each elliptic integrand integrable. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapFormulaKernel

open MeasureTheory Set
open ConvolutionLineTest (lineTest lineTest_eq_zero)
open ConvolutionLineTestSmooth (lineTest_contDiff)

theorem integrableOn_lineTest_mul_cosh_div {α : ℝ} (hα : α < 1) :
    IntegrableOn (fun x => lineTest x * (Real.cosh (x / 2) / (Real.cosh x - α))) (Ioi 0) := by
  have hk : Continuous (fun x : ℝ => Real.cosh (x / 2) / (Real.cosh x - α)) :=
    (Real.continuous_cosh.comp (continuous_id.div_const 2)).div
      (Real.continuous_cosh.sub continuous_const)
      (fun x => (sub_pos.mpr (hα.trans_le (Real.one_le_cosh x))).ne')
  have hh : HasCompactSupport
      (fun x => lineTest x * (Real.cosh (x / 2) / (Real.cosh x - α))) := by
    have hc : IsCompact (Icc (-(6 / 5) : ℝ) (6 / 5)) := isCompact_Icc
    refine HasCompactSupport.intro' hc isClosed_Icc ?_
    intro x hx
    have hcut : 6 / 5 < |x| := lt_of_not_ge fun habs => hx (abs_le.mp habs)
    simp only [lineTest_eq_zero hcut, zero_mul]
  exact ((lineTest_contDiff.continuous.mul hk).integrable_of_hasCompactSupport hh).integrableOn

end Bolza.SpectralTrace.SigmaCapFormulaKernel
