/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.LineExclusion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Transform margins for the surface test at scale `3/4`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.BallTestMargins

open Set
open scoped BigOperators

/-! ### Four terms of the sine series -/

private theorem nonneg_of_deriv {f f' : ℝ → ℝ} (h0 : f 0 = 0) (hd : ∀ x, HasDerivAt f (f' x) x)
    (hf : ∀ x, 0 ≤ x → 0 ≤ f' x) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
    (fun y _ => (hd y).continuousAt.continuousWithinAt) (fun y _ => (hd y).differentiableAt.differentiableWithinAt)
    fun y hy => by rw [(hd y).deriv]; exact hf y (interior_subset hy)
  rw [← h0]
  exact hm self_mem_Ici hx hx

private theorem hpow (n : ℕ) (c x : ℝ) : HasDerivAt (fun y : ℝ => c * y ^ (n + 1)) (c * ((n + 1 : ℕ) * x ^ n)) x := by
  simpa using (hasDerivAt_pow (n + 1) x).const_mul c

private theorem cos_le_four {x : ℝ} (hx : 0 ≤ x) : 0 ≤ 1 - 1 / 2 * x ^ 2 + 1 / 24 * x ^ 4 - Real.cos x := by
  refine nonneg_of_deriv (f := fun x => 1 - 1 / 2 * x ^ 2 + 1 / 24 * x ^ 4 - Real.cos x)
    (f' := fun x => Real.sin x - (x - x ^ 3 / 6)) (by simp) (fun x => ?_)
    (fun x hx => sub_nonneg.2 (Real.sin_ge_sub_cube hx)) hx
  exact ((((hpow 1 (1 / 2) x).const_sub 1).add (hpow 3 (1 / 24) x)).sub (Real.hasDerivAt_cos x)).congr_deriv (by push_cast; ring)

private theorem sin_le_five {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x - 1 / 6 * x ^ 3 + 1 / 120 * x ^ 5 - Real.sin x := by
  refine nonneg_of_deriv (f := fun x => x - 1 / 6 * x ^ 3 + 1 / 120 * x ^ 5 - Real.sin x)
    (f' := fun x => 1 - 1 / 2 * x ^ 2 + 1 / 24 * x ^ 4 - Real.cos x) (by simp) (fun x => ?_) (fun x hx => cos_le_four hx) hx
  exact ((((hasDerivAt_id' x).sub (hpow 2 (1 / 6) x)).add (hpow 4 (1 / 120) x)).sub (Real.hasDerivAt_sin x)).congr_deriv (by push_cast; ring)

private theorem cos_ge_six {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ Real.cos x - (1 - 1 / 2 * x ^ 2 + 1 / 24 * x ^ 4 - 1 / 720 * x ^ 6) := by
  refine nonneg_of_deriv (f := fun x => Real.cos x - (1 - 1 / 2 * x ^ 2 + 1 / 24 * x ^ 4 - 1 / 720 * x ^ 6))
    (f' := fun x => x - 1 / 6 * x ^ 3 + 1 / 120 * x ^ 5 - Real.sin x) (by simp) (fun x => ?_) (fun x hx => sin_le_five hx) hx
  exact ((Real.hasDerivAt_cos x).sub ((((hpow 1 (1 / 2) x).const_sub 1).add (hpow 3 (1 / 24) x)).sub (hpow 5 (1 / 720) x))).congr_deriv (by push_cast; ring)

theorem sin_ge_seven {x : ℝ} (hx : 0 ≤ x) : x - 1 / 6 * x ^ 3 + 1 / 120 * x ^ 5 - 1 / 5040 * x ^ 7 ≤ Real.sin x := by
  refine sub_nonneg.1 (nonneg_of_deriv (f := fun x => Real.sin x - (x - 1 / 6 * x ^ 3 + 1 / 120 * x ^ 5 - 1 / 5040 * x ^ 7))
    (f' := fun x => Real.cos x - (1 - 1 / 2 * x ^ 2 + 1 / 24 * x ^ 4 - 1 / 720 * x ^ 6)) (by simp) (fun x => ?_)
    (fun x hx => cos_ge_six hx) hx)
  exact ((Real.hasDerivAt_sin x).sub ((((hasDerivAt_id' x).sub (hpow 2 (1 / 6) x)).add (hpow 4 (1 / 120) x)).sub (hpow 6 (1 / 5040) x))).congr_deriv (by push_cast; ring)

theorem sinc_lower {y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 ≤ 3231 / 1600) : 139 / 200 ≤ Real.sinc y := by
  rcases eq_or_lt_of_le hy with rfl | hy0
  · norm_num
  · rw [Real.sinc_of_ne_zero hy0.ne', le_div_iff₀ hy0]
    refine le_trans ?_ (sin_ge_seven hy)
    have hu : 0 ≤ y ^ 2 := sq_nonneg y
    have hp : 139 / 200 ≤ 1 - 1 / 6 * y ^ 2 + 1 / 120 * (y ^ 2) ^ 2 - 1 / 5040 * (y ^ 2) ^ 3 := by
      nlinarith [mul_nonneg hu (sub_nonneg.2 h), mul_nonneg (mul_nonneg hu hu) (sub_nonneg.2 h)]
    calc 139 / 200 * y ≤ (1 - 1 / 6 * y ^ 2 + 1 / 120 * (y ^ 2) ^ 2 - 1 / 5040 * (y ^ 2) ^ 3) * y :=
          mul_le_mul_of_nonneg_right hp hy
      _ = _ := by ring

theorem sinh_ge_three {x : ℝ} (hx : 0 ≤ x) : x + 1 / 6 * x ^ 3 ≤ Real.sinh x := by
  have hc {x : ℝ} (hx : 0 ≤ x) : 0 ≤ Real.cosh x - (1 + 1 / 2 * x ^ 2) := by
    refine nonneg_of_deriv (f := fun x => Real.cosh x - (1 + 1 / 2 * x ^ 2)) (f' := fun x => Real.sinh x - x) (by simp)
      (fun x => ?_) (fun x hx => sub_nonneg.2 (Real.self_le_sinh_iff.2 hx)) hx
    exact ((Real.hasDerivAt_cosh x).sub ((hpow 1 (1 / 2) x).const_add 1)).congr_deriv (by push_cast; ring)
  refine sub_nonneg.1 (nonneg_of_deriv (f := fun x => Real.sinh x - (x + 1 / 6 * x ^ 3))
    (f' := fun x => Real.cosh x - (1 + 1 / 2 * x ^ 2)) (by simp) (fun x => ?_) (fun x hx => hc hx) hx)
  exact ((Real.hasDerivAt_sinh x).sub ((hasDerivAt_id' x).add (hpow 2 (1 / 6) x))).congr_deriv (by push_cast; ring)

/-! ### Weights of the ball test at scale 3/4 -/

/-- The fourth power of the sine quotient at `(3/4) √(e - 1/4)`; for `e < 1/4` the argument is imaginary. -/
def ballWeight (e : ℝ) : ℝ :=
  if 1 / 4 ≤ e then Real.sinc (3 / 4 * Real.sqrt (e - 1 / 4)) ^ 4
  else (Real.sinh (3 / 4 * Real.sqrt (1 / 4 - e)) / (3 / 4 * Real.sqrt (1 / 4 - e))) ^ 4

theorem ballWeight_zero : (131 / 128 : ℝ) ^ 4 ≤ ballWeight 0 := by
  have hs : Real.sqrt (1 / 4 - 0) = 1 / 2 := by
    rw [show (1 / 4 - 0 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [ballWeight, if_neg (by norm_num), hs]
  refine pow_le_pow_left₀ (by norm_num) ?_ 4
  rw [le_div_iff₀ (by norm_num)]
  exact le_trans (by norm_num) (sinh_ge_three (x := 3 / 4 * (1 / 2)) (by norm_num))

theorem ballWeight_lower {e : ℝ} (he : e ≤ 96 / 25) : (139 / 200 : ℝ) ^ 4 ≤ ballWeight e := by
  unfold ballWeight
  split_ifs with h
  · refine pow_le_pow_left₀ (by norm_num) (sinc_lower (by positivity) ?_) 4
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  · have hy : 0 < 3 / 4 * Real.sqrt (1 / 4 - e) := mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith))
    refine pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num : (139 / 200 : ℝ) ≤ 1) ?_) 4
    rw [le_div_iff₀ hy, one_mul]
    exact Real.self_le_sinh_iff.2 hy.le

/-- A constant and six more modes at or below `3.84` do not fit under `(32/9) log 2`. -/
theorem cap_lt_seven_modes (e : Fin 6 → ℝ) (he : ∀ j, e j ≤ 96 / 25) :
    32 / 9 * Real.log 2 < ballWeight 0 + ∑ j, ballWeight (e j) := by
  have h1 : ∑ _j : Fin 6, (139 / 200 : ℝ) ^ 4 ≤ ∑ j, ballWeight (e j) := Finset.sum_le_sum fun j _ => ballWeight_lower (he j)
  have h2 := ballWeight_zero
  have h3 := Real.log_two_lt_d9
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  norm_num at h1 h2 h3
  linarith

end Bolza.SpectralTrace.BallTestMargins

#print axioms Bolza.SpectralTrace.BallTestMargins.cap_lt_seven_modes
