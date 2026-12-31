/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCapNumericsKernel
public import Bolza.SpectralTrace.SigmaCapNumericsMass
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

public section

namespace Bolza.SpectralTrace.SigmaCapNumericsElliptic

open Set MeasureTheory
open SigmaCapNumericsKernel SigmaCapNumericsSpline SigmaCapNumericsMass

private theorem elliptic_continuous : Continuous (fun x => spline x * kσ x) :=
  spline_continuous.mul kσ_continuous

theorem elliptic_integrable : IntegrableOn (fun x => spline x * kσ x) (Ioi (0 : ℝ)) := by
  apply Integrable.integrableOn
  refine elliptic_continuous.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -(6 / 5 : ℝ)) (b := 6 / 5)) ?_)
  intro x hx
  change spline x * kσ x ≠ 0 at hx
  apply abs_le.mp
  exact le_of_not_gt fun h => hx (by rw [spline_eq_zero h.le, zero_mul])

private theorem elliptic_core_bound :
    (∫ x in (0 : ℝ)..(3 / 5), spline x * kσ x) ≤ -209 / 1152 := by
  have hc : Continuous (fun x => (-19 / 48 : ℝ) * spline x) :=
    continuous_const.mul spline_continuous
  calc
    _ ≤ ∫ x in (0 : ℝ)..(3 / 5), (-19 / 48 : ℝ) * spline x := by
      apply intervalIntegral.integral_mono_on (by norm_num) (elliptic_continuous.intervalIntegrable _ _)
        (hc.intervalIntegrable _ _)
      intro x hx
      simpa only [mul_comm (spline x)] using
        mul_le_mul_of_nonneg_left (kσ_le hx.1 hx.2) (spline_nonneg x)
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_spline_Ioc_half]
      norm_num

private theorem elliptic_edge_nonpos :
    (∫ x in (3 / 5 : ℝ)..(6 / 5), spline x * kσ x) ≤ 0 := by
  rw [intervalIntegral.integral_of_le (by norm_num : (3 / 5 : ℝ) ≤ 6 / 5)]
  apply integral_nonpos_of_ae
  apply (ae_restrict_iff' measurableSet_Ioc).mpr
  exact ae_of_all _ fun x hx =>
    mul_nonpos_of_nonneg_of_nonpos (spline_nonneg x)
      (kσ_nonpos ((by norm_num : (0 : ℝ) ≤ 3 / 5).trans hx.1.le) hx.2)

theorem elliptic_bound : (∫ x in Ioi (0 : ℝ), spline x * kσ x) ≤ -209 / 1152 := by
  have hcut : (∫ x in Ioi (0 : ℝ), spline x * kσ x) =
      ∫ x in (0 : ℝ)..(6 / 5), spline x * kσ x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6 / 5)]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro x hx
    have h : 6 / 5 < x := lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩
    rw [spline_eq_zero (h.le.trans (le_abs_self x)), zero_mul]
  rw [hcut, ← intervalIntegral.integral_add_adjacent_intervals
    (elliptic_continuous.intervalIntegrable (0 : ℝ) (3 / 5))
    (elliptic_continuous.intervalIntegrable (3 / 5 : ℝ) (6 / 5))]
  linarith only [elliptic_core_bound, elliptic_edge_nonpos]

end Bolza.SpectralTrace.SigmaCapNumericsElliptic
