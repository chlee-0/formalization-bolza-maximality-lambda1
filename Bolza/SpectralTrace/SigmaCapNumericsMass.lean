/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCapNumericsSpline
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Bolza.SpectralTrace.SigmaCapNumericsMass

open Set MeasureTheory
open SigmaCapNumericsSpline

private theorem integral_core :
    (∫ x in (0 : ℝ)..(3 / 5), core x) = 11 / 24 := by
  let P : ℝ → ℝ := fun x => (10 / 9) * x - (125 / 81) * x ^ 3 + (625 / 648) * x ^ 4
  have hd (x : ℝ) : HasDerivAt P (core x) x := by
    have hi := hasDerivAt_id' x
    apply (((hi.const_mul (10 / 9)).fun_sub ((hi.fun_pow 3).const_mul (125 / 81))).fun_add
      ((hi.fun_pow 4).const_mul (625 / 648))).congr_deriv
    unfold core
    norm_num <;> ring
  have hc : Continuous core := by unfold core; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  norm_num [P]

private theorem integral_edge :
    (∫ x in (3 / 5 : ℝ)..(6 / 5), edge x) = 1 / 24 := by
  let P : ℝ → ℝ := fun x => -(625 / 1944) * (6 / 5 - x) ^ 4
  have hd (x : ℝ) : HasDerivAt P (edge x) x := by
    apply ((((hasDerivAt_id' x).const_sub (6 / 5)).fun_pow 4).const_mul (-(625 / 1944))).congr_deriv
    unfold edge
    norm_num <;> ring
  have hc : Continuous edge := by unfold edge; fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable _ _)]
  norm_num [P]

theorem integral_spline_Ioc_half : (∫ x in (0 : ℝ)..(3 / 5), spline x) = 11 / 24 := by
  rw [← integral_core]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 5)]
  exact fun _ hx => spline_core hx.1 hx.2

private theorem integral_spline_edge : (∫ x in (3 / 5 : ℝ)..(6 / 5), spline x) = 1 / 24 := by
  rw [← integral_edge]
  apply intervalIntegral.integral_congr
  rw [uIcc_of_le (by norm_num : (3 / 5 : ℝ) ≤ 6 / 5)]
  exact fun _ hx => spline_edge hx.1 hx.2

theorem integral_spline_Ioi : (∫ x in Ioi (0 : ℝ), spline x) = 1 / 2 := by
  calc
    _ = ∫ x in (0 : ℝ)..(6 / 5), spline x := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6 / 5)]
      apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
      intro x hx
      have h : 6 / 5 < x := lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩
      exact spline_eq_zero (h.le.trans (le_abs_self x))
    _ = (∫ x in (0 : ℝ)..(3 / 5), spline x) + ∫ x in (3 / 5 : ℝ)..(6 / 5), spline x :=
      (intervalIntegral.integral_add_adjacent_intervals (spline_continuous.intervalIntegrable _ _)
        (spline_continuous.intervalIntegrable _ _)).symm
    _ = _ := by rw [integral_spline_Ioc_half, integral_spline_edge]; norm_num

theorem integral_spline : (∫ x, spline x) = 1 := by
  have h (x : ℝ) : spline |x| = spline x := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx, spline_even x]
  have he := integral_comp_abs (f := spline)
  simp_rw [h, integral_spline_Ioi] at he
  rw [he]
  norm_num

end Bolza.SpectralTrace.SigmaCapNumericsMass
