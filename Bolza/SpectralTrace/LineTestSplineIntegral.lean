/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineTestSplineDifference
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Convolution with one box integrates the truncated power and adds one difference. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.LineTestSplineIntegral

open MeasureTheory Set
open scoped Convolution
open ConvolutionLineTestBox (M box d convolve_box)
open LineTestSplineDifference

private theorem continuous_trunc (n : ℕ) : Continuous (trunc n) := by
  unfold trunc
  fun_prop

private theorem integral_trunc_nonpos (n : ℕ) (hn : n ≠ 0) {a b : ℝ}
    (hab : a ≤ b) (hb : b ≤ 0) :
    (∫ x in a..b, trunc n x) = (trunc (n + 1) b - trunc (n + 1) a) / ((n : ℝ) + 1) := by
  calc
    _ = ∫ _ in a..b, (0 : ℝ) := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro x hx
      simp only [trunc, max_eq_left (hx.2.trans hb), zero_pow hn]
    _ = _ := by
      simp [trunc, max_eq_left (hab.trans hb), max_eq_left hb, zero_pow (Nat.succ_ne_zero n)]

private theorem integral_power (n : ℕ) (a b : ℝ) :
    (∫ x in a..b, x ^ n) = (b ^ (n + 1) - a ^ (n + 1)) / ((n : ℝ) + 1) := by
  have hden : (n : ℝ) + 1 ≠ 0 := by positivity
  have hcancel (x : ℝ) : ((n : ℝ) + 1) * x ^ n / ((n : ℝ) + 1) = x ^ n := by
    rw [mul_comm, mul_div_cancel_right₀ _ hden]
  have hd (x : ℝ) :
      HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1)) (x ^ n) x := by
    simpa only [id_eq, Nat.cast_add, Nat.cast_one, show n + 1 - 1 = n from rfl, mul_one,
      hcancel] using (((hasDerivAt_id' x).fun_pow (n + 1)).div_const ((n : ℝ) + 1))
  have hc : Continuous (fun x : ℝ => x ^ n) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hc.intervalIntegrable a b),
    sub_div]

private theorem integral_trunc_nonneg (n : ℕ) {a b : ℝ} (hab : a ≤ b) (ha : 0 ≤ a) :
    (∫ x in a..b, trunc n x) = (trunc (n + 1) b - trunc (n + 1) a) / ((n : ℝ) + 1) := by
  calc
    _ = ∫ x in a..b, x ^ n := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab]
      intro x hx
      simp only [trunc, max_eq_right (ha.trans hx.1)]
    _ = _ := by
      rw [integral_power]
      simp only [trunc, max_eq_right (ha.trans hab), max_eq_right ha]

private theorem integral_trunc (n : ℕ) (hn : n ≠ 0) {a b : ℝ} (hab : a ≤ b) :
    (∫ x in a..b, trunc n x) = (trunc (n + 1) b - trunc (n + 1) a) / ((n : ℝ) + 1) := by
  by_cases hb : b ≤ 0
  · exact integral_trunc_nonpos n hn hab hb
  by_cases ha : 0 ≤ a
  · exact integral_trunc_nonneg n hab ha
  have ha' : a ≤ 0 := le_of_not_ge ha
  have hb' : 0 ≤ b := le_of_not_ge hb
  have hc := continuous_trunc n
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable a 0) (hc.intervalIntegrable 0 b),
    integral_trunc_nonpos n hn ha' le_rfl, integral_trunc_nonneg n hb' le_rfl]
  simp [trunc, max_eq_left ha', zero_pow (Nat.succ_ne_zero n)]

private theorem continuous_iterate_difference (k n : ℕ) :
    Continuous ((difference^[k]) (trunc n)) := by
  induction k with
  | zero => exact continuous_trunc n
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change Continuous (fun x => (difference^[k]) (trunc n) (x + d) -
      (difference^[k]) (trunc n) (x - d))
    exact (ih.comp (continuous_id.add continuous_const)).sub
      (ih.comp (continuous_id.sub continuous_const))

private theorem integral_iterate_difference (k n : ℕ) (hn : n ≠ 0) (a b : ℝ) (hab : a ≤ b) :
    (∫ x in a..b, (difference^[k]) (trunc n) x) =
      ((difference^[k]) (trunc (n + 1)) b - (difference^[k]) (trunc (n + 1)) a) /
        ((n : ℝ) + 1) := by
  induction k generalizing a b with
  | zero => exact integral_trunc n hn hab
  | succ k ih =>
    have hc := continuous_iterate_difference k n
    have hplus : Continuous (fun x => (difference^[k]) (trunc n) (x + d)) :=
      hc.comp (continuous_id.add continuous_const)
    have hminus : Continuous (fun x => (difference^[k]) (trunc n) (x - d)) :=
      hc.comp (continuous_id.sub continuous_const)
    simp only [Function.iterate_succ_apply', difference]
    rw [intervalIntegral.integral_sub (hplus.intervalIntegrable a b) (hminus.intervalIntegrable a b),
      intervalIntegral.integral_comp_add_right, intervalIntegral.integral_comp_sub_right,
      ih (a + d) (b + d) (by linarith only [hab]),
      ih (a - d) (b - d) (by linarith only [hab])]
    ring

theorem convolve_iterate_difference (c : ℝ) (k n : ℕ) (hn : n ≠ 0) :
    (fun x => c * (difference^[k]) (trunc n) x) ⋆[M, volume] box =
      fun x => ((2 * d)⁻¹ * c / ((n : ℝ) + 1)) * (difference^[k + 1]) (trunc (n + 1)) x := by
  funext x
  have hd : 0 ≤ d := by norm_num [d]
  have h : x - d ≤ x + d := by linarith only [hd]
  rw [convolve_box, intervalIntegral.integral_const_mul, integral_iterate_difference k n hn _ _ h,
    Function.iterate_succ_apply', difference]
  ring

end Bolza.SpectralTrace.LineTestSplineIntegral
