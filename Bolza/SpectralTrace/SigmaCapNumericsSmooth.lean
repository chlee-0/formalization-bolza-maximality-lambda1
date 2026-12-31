/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCapNumericsSpline
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

public section

namespace Bolza.SpectralTrace.SigmaCapNumericsSmooth

open Set Filter
open scoped Topology
open SigmaCapNumericsSpline

private theorem hasDerivAt_truncPow (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y : ℝ => max 0 y ^ (n + 2)) (((n + 2 : ℕ) : ℝ) * max 0 x ^ (n + 1)) x := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · rw [max_eq_left hn.le, zero_pow (Nat.succ_ne_zero n), mul_zero]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hn] with y hy
    rw [max_eq_left (mem_Iio.mp hy).le, zero_pow (Nat.succ_ne_zero (n + 1))]
  · rw [max_self, zero_pow (Nat.succ_ne_zero n), mul_zero, hasDerivAt_iff_tendsto_slope]
    have hc : Continuous (fun y : ℝ => max 0 y ^ (n + 1)) := by fun_prop
    have hlim : Tendsto (fun y : ℝ => max 0 y ^ (n + 1)) (𝓝[≠] 0) (𝓝 0) := by
      have h : Tendsto (fun y : ℝ => max 0 y ^ (n + 1)) (𝓝 (0 : ℝ))
          (𝓝 (max 0 (0 : ℝ) ^ (n + 1))) := hc.continuousAt
      simpa [zero_pow (Nat.succ_ne_zero n)] using
        h.mono_left (nhdsWithin_le_nhds : 𝓝[≠] (0 : ℝ) ≤ 𝓝 0)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := by simpa using hy
    simp only [slope_def_field, max_self, zero_pow (Nat.succ_ne_zero (n + 1)), sub_zero]
    rcases le_total y 0 with hn | hp
    · rw [max_eq_left hn, zero_pow (Nat.succ_ne_zero (n + 1)), zero_pow (Nat.succ_ne_zero n), zero_div]
    · rw [max_eq_right hp, pow_succ y (n + 1), mul_div_cancel_right₀ _ hy0]
  · rw [max_eq_right hp.le]
    have hd := (hasDerivAt_id' x).fun_pow (n + 2)
    simp only [id_eq, mul_one, show n + 2 - 1 = n + 1 from rfl] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hp] with y hy
    rw [max_eq_right (mem_Ioi.mp hy).le]

private theorem contDiff_truncCube : ContDiff ℝ 2 (fun x : ℝ => max 0 x ^ 3) := by
  have h3 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => max 0 y ^ 3) (3 * max 0 x ^ 2) x := by
    intro x
    simpa using hasDerivAt_truncPow 1 x
  have h2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => max 0 y ^ 2) (2 * max 0 x) x := by
    intro x
    simpa using hasDerivAt_truncPow 0 x
  have ht : ContDiff ℝ 1 (fun x : ℝ => max 0 x ^ 2) := by
    apply contDiff_one_iff_deriv.mpr
    refine ⟨fun x => (h2 x).differentiableAt, ?_⟩
    have he : deriv (fun x : ℝ => max 0 x ^ 2) = fun x => 2 * max 0 x :=
      funext fun x => (h2 x).deriv
    rw [he]
    fun_prop
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun x => (h3 x).differentiableAt, by simp, ?_⟩
  have he : deriv (fun x : ℝ => max 0 x ^ 3) = fun x => 3 * max 0 x ^ 2 :=
    funext fun x => (h3 x).deriv
  rw [he]
  exact contDiff_const.mul ht

theorem spline_contDiff : ContDiff ℝ 2 spline := by
  have hp : ∀ c : ℝ, ContDiff ℝ 2 (fun x : ℝ => max 0 (x + c) ^ 3) :=
    fun c => contDiff_truncCube.comp (by fun_prop : ContDiff ℝ 2 (fun x : ℝ => x + c))
  have hm : ∀ c : ℝ, ContDiff ℝ 2 (fun x : ℝ => max 0 (x - c) ^ 3) := by
    intro c
    simpa only [sub_eq_add_neg] using hp (-c)
  rw [spline_eq_trunc_fun]
  exact contDiff_const.mul
    (((((hp _).sub (contDiff_const.mul (hp _))).add
      (contDiff_const.mul contDiff_truncCube)).sub
      (contDiff_const.mul (hm _))).add (hm _))

private theorem deriv_eq_on_Icc {f : ℝ → ℝ} {a b x D : ℝ}
    (hx : x ∈ Icc a b) (hab : a < b) (hf : HasDerivAt f D x)
    (he : EqOn spline f (Icc a b)) : deriv spline x = D := by
  have huniq := (uniqueDiffOn_Icc hab) x hx
  have hd := (spline_contDiff.differentiable (by norm_num) x).hasDerivAt
  have hf' : HasDerivWithinAt spline D (Icc a b) x :=
    hf.hasDerivWithinAt.congr (fun y hy => he hy) (he hx)
  exact (hd.hasDerivWithinAt.derivWithin huniq).symm.trans (hf'.derivWithin huniq)

theorem deriv_spline_core {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3 / 5) :
    deriv spline x = -(250 / 27) * x + (625 / 54) * x ^ 2 := by
  have hd := hasDerivAt_id' x
  apply deriv_eq_on_Icc (f := core) (a := 0) (b := 3 / 5) ⟨hx, h⟩ (by norm_num)
  · unfold core
    have hD := (((hd.fun_pow 2).const_mul (125 / 27)).const_sub (10 / 9)).fun_add
      ((hd.fun_pow 3).const_mul (625 / 162))
    apply hD.congr_deriv
    norm_num <;> ring
  · intro y hy
    exact spline_core hy.1 hy.2

theorem deriv_spline_edge {x : ℝ} (hx : 3 / 5 ≤ x) (h : x ≤ 6 / 5) :
    deriv spline x = -(625 / 162) * (6 / 5 - x) ^ 2 := by
  apply deriv_eq_on_Icc (f := edge) (a := 3 / 5) (b := 6 / 5) ⟨hx, h⟩ (by norm_num)
  · unfold edge
    apply ((((hasDerivAt_id' x).const_sub (6 / 5)).fun_pow 3).const_mul (625 / 486)).congr_deriv
    norm_num <;> ring
  · intro y hy
    exact spline_edge hy.1 hy.2

theorem deriv_spline_eq_zero {x : ℝ} (h : 6 / 5 < |x|) : deriv spline x = 0 := by
  have hs : IsOpen {y : ℝ | 6 / 5 < |y|} := isOpen_lt continuous_const continuous_abs
  apply ((hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_).deriv
  filter_upwards [hs.mem_nhds h] with y hy
  exact spline_eq_zero (show 6 / 5 < |y| from hy).le

theorem deriv_spline_nonpos {x : ℝ} (hx : 0 ≤ x) : deriv spline x ≤ 0 := by
  by_cases h : x ≤ 3 / 5
  · rw [deriv_spline_core hx h, show -(250 / 27) * x + (625 / 54) * x ^ 2 =
      x * (-(250 / 27) + (625 / 54) * x) by ring]
    exact mul_nonpos_of_nonneg_of_nonpos hx (by linarith)
  · by_cases h' : x ≤ 6 / 5
    · rw [deriv_spline_edge (le_of_not_ge h) h']
      exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _)
    · exact le_of_eq (deriv_spline_eq_zero (by rw [abs_of_nonneg hx]; exact lt_of_not_ge h'))

end Bolza.SpectralTrace.SigmaCapNumericsSmooth
