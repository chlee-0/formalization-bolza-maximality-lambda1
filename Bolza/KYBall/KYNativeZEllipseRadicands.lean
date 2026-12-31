/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartVertexJoukowski

/-! Positive real parts of the root arguments on the filled ellipses
of the forward KY square. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZEllipseRadicands

open Complex Set
open ThinPartEllipseDomain (ellipse minor)

/-- The filled ellipse with radius two bounds the imaginary part of
the complex first coordinate. -/
theorem q_im_bound {q : ℂ} (hq : q ∈ ellipse 0 1 2) : |q.im| ≤ 3 / 8 := by
  have h := (ThinPartEllipseDomain.ellipse_bounds 0 1 2 (by norm_num) (by norm_num) q hq).2
  norm_num [minor] at h ⊢
  exact h

/-- The filled ellipse with radius three bounds the imaginary part of
the complex second coordinate. -/
theorem t_im_bound {t : ℂ} (ht : t ∈ ellipse 0 1 3) : |t.im| ≤ 2 / 3 := by
  have h := (ThinPartEllipseDomain.ellipse_bounds 0 1 3 (by norm_num) (by norm_num) t ht).2
  norm_num [minor] at h ⊢
  exact h

private theorem fourth_re (z : ℂ) :
    (z ^ 4).re = (z.re ^ 2 - 3 * z.im ^ 2) ^ 2 - 8 * z.im ^ 4 := by
  rw [show z ^ 4 = (z * z) * (z * z) by ring]
  simp only [mul_re, mul_im]
  ring

theorem q_slice_radicand {q : ℂ} (hq : q ∈ ellipse 0 1 2)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (175 / 256 : ℝ) ≤ ((1 : ℂ) + q ^ 4 * (1 + (t : ℂ) ^ 2)).re := by
  have him := pow_le_pow_left₀ (abs_nonneg q.im) (q_im_bound hq) 4
  rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ q.im ^ 4)] at him
  have hq4 : -(81 / 512 : ℝ) ≤ (q ^ 4).re := by
    rw [fourth_re]
    nlinarith only [him, sq_nonneg (q.re ^ 2 - 3 * q.im ^ 2)]
  have ht2 : t ^ 2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ ht.1 ht.2 2
  have hMul : -(81 / 512 : ℝ) * 2 ≤ (q ^ 4).re * (1 + t ^ 2) :=
    (mul_le_mul_of_nonpos_left (by linarith only [ht2] : 1 + t ^ 2 ≤ 2)
      (by norm_num : -(81 / 512 : ℝ) ≤ 0)).trans
      (mul_le_mul_of_nonneg_right hq4 (by positivity))
  have hRe : ((1 : ℂ) + q ^ 4 * (1 + (t : ℂ) ^ 2)).re =
      1 + (q ^ 4).re * (1 + t ^ 2) := by
    have h : 1 + (t : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [h]
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero]
  rw [hRe]
  linarith only [hMul]

theorem t_slice_radicand (q : ℝ) {t : ℂ} (ht : t ∈ ellipse 0 1 3) :
    (1 : ℝ) ≤ ((1 : ℂ) + (q : ℂ) ^ 4 * (1 + t ^ 2)).re := by
  have him := pow_le_pow_left₀ (abs_nonneg t.im) (t_im_bound ht) 2
  rw [sq_abs] at him
  have hRe : 0 ≤ (1 + t ^ 2).re := by
    rw [add_re, one_re, pow_two, mul_re]
    nlinarith only [him, sq_nonneg t.re]
  rw [← ofReal_pow]
  simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) hRe)

theorem t_slice_root_args {t : ℂ} (ht : t ∈ ellipse 0 1 3) :
    0 < (1 + I * t).re ∧ 0 < (1 - I * t).re := by
  have h := abs_le.mp (t_im_bound ht)
  simp only [add_re, sub_re, one_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]
  constructor <;> linarith

end Bolza.KYBall.KYNativeZEllipseRadicands

#print axioms Bolza.KYBall.KYNativeZEllipseRadicands.q_im_bound
#print axioms Bolza.KYBall.KYNativeZEllipseRadicands.t_im_bound
#print axioms Bolza.KYBall.KYNativeZEllipseRadicands.q_slice_radicand
#print axioms Bolza.KYBall.KYNativeZEllipseRadicands.t_slice_radicand
#print axioms Bolza.KYBall.KYNativeZEllipseRadicands.t_slice_root_args
