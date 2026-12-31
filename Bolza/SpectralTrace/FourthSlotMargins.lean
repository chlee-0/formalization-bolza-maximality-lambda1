/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.BallTestMargins

/-! The margins of the seven-mode test at scale `3/4` for eigenvalues at most `39/10` (`BallTestMargins` has `96/25`). The cap
`(32/9) log 2` and the test do not change. The margin is `0.002`; at `3.91` the test does not exclude seven modes. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.FourthSlotMargins

open BallTestMargins (ballWeight ballWeight_zero sin_ge_seven)

theorem sinc_lower {y : ℝ} (hy : 0 ≤ y) (h : y ^ 2 ≤ 657 / 320) : 432 / 625 ≤ Real.sinc y := by
  rcases eq_or_lt_of_le hy with rfl | hy0
  · norm_num
  · rw [Real.sinc_of_ne_zero hy0.ne', le_div_iff₀ hy0]
    refine le_trans ?_ (sin_ge_seven hy)
    have hp : 432 / 625 ≤ 1 - 1 / 6 * y ^ 2 + 1 / 120 * (y ^ 2) ^ 2 - 1 / 5040 * (y ^ 2) ^ 3 := by
      have hu : 0 ≤ y ^ 2 := sq_nonneg y
      generalize y ^ 2 = u at h hu
      have hf : 0 ≤ (657 / 320 - u) * (1 / 6 - (u + 657 / 320) / 120 + (u ^ 2 + u * (657 / 320) + (657 / 320) ^ 2) / 5040) :=
        mul_nonneg (by linarith) (by nlinarith [sq_nonneg u])
      nlinarith [hf]
    calc 432 / 625 * y ≤ (1 - 1 / 6 * y ^ 2 + 1 / 120 * (y ^ 2) ^ 2 - 1 / 5040 * (y ^ 2) ^ 3) * y :=
          mul_le_mul_of_nonneg_right hp hy
      _ = _ := by ring

theorem ballWeight_lower {e : ℝ} (he : e ≤ 39 / 10) : (432 / 625 : ℝ) ^ 4 ≤ ballWeight e := by
  unfold ballWeight
  split_ifs with h
  · refine pow_le_pow_left₀ (by norm_num) (sinc_lower (by positivity) ?_) 4
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    linarith
  · have hy : 0 < 3 / 4 * Real.sqrt (1 / 4 - e) := mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith))
    refine pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num : (432 / 625 : ℝ) ≤ 1) ?_) 4
    rw [le_div_iff₀ hy, one_mul]
    exact Real.self_le_sinh_iff.2 hy.le

/-- A constant and six more modes at or below `3.9` do not fit under `(32/9) log 2`. -/
theorem cap_lt_seven_modes (e : Fin 6 → ℝ) (he : ∀ j, e j ≤ 39 / 10) :
    32 / 9 * Real.log 2 < ballWeight 0 + ∑ j, ballWeight (e j) := by
  have h1 : ∑ _j : Fin 6, (432 / 625 : ℝ) ^ 4 ≤ ∑ j, ballWeight (e j) := Finset.sum_le_sum fun j _ => ballWeight_lower (he j)
  have h2 := ballWeight_zero
  have h3 := Real.log_two_lt_d9
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  norm_num at h1 h2 h3
  linarith

end Bolza.SpectralTrace.FourthSlotMargins

#print axioms Bolza.SpectralTrace.FourthSlotMargins.sinc_lower
#print axioms Bolza.SpectralTrace.FourthSlotMargins.ballWeight_lower
#print axioms Bolza.SpectralTrace.FourthSlotMargins.cap_lt_seven_modes
