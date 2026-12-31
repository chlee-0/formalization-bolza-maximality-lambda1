/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelTriangularHalfTest
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Recover the triangular test from the literal inverse density on the
interval away from the singular origin. -/

noncomputable section

open MeasureTheory Set

namespace Bolza.SpectralTrace.AbelHalfTestPrimitive

open AbelInversionTest (pointPairArg testQ testQ_pointPairArg)
open AbelTriangularHalfTest (triangular hasDerivAt_testQ)

/-- The one-dimensional integral left after the beta integral releases
the triangular upper endpoint. The singular origin is outside the interval. -/
theorem integral_density_eq_testQ {c R u : ℝ} (hR : 0 ≤ R)
    (hu : 0 < u) (hcut : u < pointPairArg R) :
    (∫ v in Ioo u (pointPairArg R), c / Real.sqrt (v * (v + 4))) =
      testQ (triangular c R) u := by
  let U := pointPairArg R
  let Q := testQ (triangular c R)
  let f : ℝ → ℝ := fun v => c / Real.sqrt (v * (v + 4))
  have ht : Continuous (triangular c R) := by
    unfold triangular
    have hsub : Continuous (fun s : ℝ => R - |s|) := continuous_const.sub continuous_abs
    have hzero : Continuous (fun _ : ℝ => (0 : ℝ)) := continuous_const
    exact continuous_const.mul (hzero.max hsub)
  have hin : Continuous (fun v : ℝ => 1 + v / 2) :=
    continuous_const.add (continuous_id.div_const 2)
  have har : ContinuousOn (fun v : ℝ => Real.arcosh (1 + v / 2)) (Icc u U) :=
    Real.continuousOn_arcosh.comp hin.continuousOn fun v hv => by
      change 1 ≤ 1 + v / 2
      linarith [hu.le.trans hv.1]
  have hQ : ContinuousOn Q (Icc u U) := ht.comp_continuousOn har
  have hderiv : ∀ v ∈ Ioo u U, HasDerivAt Q (-f v) v := by
    intro v hv
    simpa only [f, neg_div] using hasDerivAt_testQ (c := c) hR (hu.trans hv.1) hv.2
  have hcont : ContinuousOn f (Icc u U) := by
    unfold f
    refine continuousOn_const.div (by fun_prop) ?_
    intro v hv
    exact (Real.sqrt_pos.2 (mul_pos (hu.trans_le hv.1) (by linarith [hu.trans_le hv.1]))).ne'
  have heven : (triangular c R).Even := fun v => by simp only [triangular, abs_neg]
  have hzero : Q U = 0 := by
    change testQ (triangular c R) (pointPairArg R) = 0
    rw [testQ_pointPairArg heven]
    simp [triangular, abs_of_nonneg hR]
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcut.le hQ hderiv
    (hcont.neg.intervalIntegrable_of_Icc hcut.le)
  rw [intervalIntegral.integral_neg, hzero, zero_sub, neg_inj] at hFTC
  change (∫ v in Ioo u U, f v) = Q u
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hcut.le]
  exact hFTC

end Bolza.SpectralTrace.AbelHalfTestPrimitive

#print axioms Bolza.SpectralTrace.AbelHalfTestPrimitive.integral_density_eq_testQ
