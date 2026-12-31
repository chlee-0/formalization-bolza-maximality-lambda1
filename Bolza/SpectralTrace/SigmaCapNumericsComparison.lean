/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCapNumericsSmooth
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Bolza.SpectralTrace.SigmaCapNumericsComparison

open Set MeasureTheory
open SigmaCapNumericsSpline SigmaCapNumericsSmooth

private theorem comparison_core :
    (∫ x in (0 : ℝ)..(3 / 5), -deriv spline x / x) = 125 / 36 := by
  let P : ℝ → ℝ := fun x => (250 / 27) * x - (625 / 108) * x ^ 2
  have hd (x : ℝ) : HasDerivAt P (250 / 27 - (625 / 54) * x) x := by
    have h := hasDerivAt_id' x
    apply ((h.const_mul (250 / 27)).fun_sub ((h.fun_pow 2).const_mul (625 / 108))).congr_deriv
    norm_num <;> ring
  calc
    _ = ∫ x in (0 : ℝ)..(3 / 5), 250 / 27 - (625 / 54) * x := by
      apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
      intro x hx
      change -deriv spline x / x = 250 / 27 - (625 / 54) * x
      rw [deriv_spline_core hx.1.le hx.2.le]
      field_simp [hx.1.ne'] <;> ring
    _ = _ := by
      have hc : Continuous (fun x : ℝ => 250 / 27 - (625 / 54) * x) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hd x) (hc.intervalIntegrable _ _)]
      norm_num [P]

private theorem comparison_edge :
    (∫ x in (3 / 5 : ℝ)..(6 / 5), -deriv spline x / x) =
      (50 / 9) * Real.log 2 - 125 / 36 := by
  let P : ℝ → ℝ := fun x => (50 / 9) * Real.log x - (250 / 27) * x + (625 / 324) * x ^ 2
  have hd (x : ℝ) (hx : 0 < x) :
      HasDerivAt P ((50 / 9) / x - 250 / 27 + (625 / 162) * x) x := by
    have h := hasDerivAt_id' x
    apply ((((Real.hasDerivAt_log hx.ne').const_mul (50 / 9)).fun_sub
      (h.const_mul (250 / 27))).fun_add ((h.fun_pow 2).const_mul (625 / 324))).congr_deriv
    norm_num <;> ring
  have hle : (3 / 5 : ℝ) ≤ 6 / 5 := by norm_num
  calc
    _ = ∫ x in (3 / 5 : ℝ)..(6 / 5), (50 / 9) / x - 250 / 27 + (625 / 162) * x := by
      apply intervalIntegral.integral_congr_Ioo_of_le hle
      intro x hx
      have hx0 : 0 < x := lt_trans (by norm_num) hx.1
      change -deriv spline x / x = (50 / 9) / x - 250 / 27 + (625 / 162) * x
      rw [deriv_spline_edge hx.1.le hx.2.le]
      field_simp [hx0.ne'] <;> ring
    _ = P (6 / 5) - P (3 / 5) := by
      have h₀ : ∀ x ∈ uIcc (3 / 5 : ℝ) (6 / 5), x ≠ 0 := by
        rw [uIcc_of_le hle]
        intro x hx
        exact (lt_of_lt_of_le (by norm_num) hx.1).ne'
      have hc : ContinuousOn (fun x : ℝ => (50 / 9) / x - 250 / 27 + (625 / 162) * x)
          (uIcc (3 / 5 : ℝ) (6 / 5)) :=
        ((continuousOn_const.div continuousOn_id h₀).sub continuousOn_const).add (by fun_prop)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x hx => by
          rw [uIcc_of_le hle] at hx
          exact hd x (lt_of_lt_of_le (by norm_num) hx.1))
        hc.intervalIntegrable
    _ = _ := by
      have hl : Real.log (6 / 5) - Real.log (3 / 5) = Real.log 2 := by
        rw [← Real.log_div (by norm_num : (6 / 5 : ℝ) ≠ 0) (by norm_num : (3 / 5 : ℝ) ≠ 0)]
        norm_num
      dsimp [P]
      linear_combination (50 / 9 : ℝ) * hl

theorem comparison_integral
    (hi : IntegrableOn (fun x => -deriv spline x / x) (Ioi 0)) :
    (∫ x in Ioi (0 : ℝ), -deriv spline x / x) = (50 / 9) * Real.log 2 := by
  have hcut :
      (∫ x in Ioi (0 : ℝ), -deriv spline x / x) =
        ∫ x in (0 : ℝ)..(6 / 5), -deriv spline x / x := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 6 / 5)]
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi Ioc_subset_Ioi_self
    intro x hx
    have hx' : 6 / 5 < x := lt_of_not_ge fun h => hx.2 ⟨hx.1, h⟩
    rw [deriv_spline_eq_zero (lt_of_lt_of_le hx' (le_abs_self x)), neg_zero, zero_div]
  rw [hcut, ← intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 3 / 5)).mpr
      (hi.mono_set Ioc_subset_Ioi_self))
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (3 / 5 : ℝ) ≤ 6 / 5)).mpr
      (hi.mono_set (fun _ hx => lt_trans (by norm_num : (0 : ℝ) < 3 / 5) hx.1))),
    comparison_core, comparison_edge]
  ring

end Bolza.SpectralTrace.SigmaCapNumericsComparison
