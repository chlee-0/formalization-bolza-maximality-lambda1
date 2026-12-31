/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.LengthSlice
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The function `tanh (a (r - 1/2))` on the ellipse with foci `0`, `1` and `ρ = 2`, for
`0 < a ≤ 1.755`: the bounds that the slices of the trapezoids use. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.LengthMap
open Set Complex KYBall.KYNativeZQuadrature ThinPartVertexJoukowski ThinPartEllipseDomain SurfaceTheta.DoubleTrial.KleinDensity

/-! ## The hyperbolic tangent on the ellipse -/

theorem tanh_facts (x y : ℝ) (hy : 0 < Real.cos y) : cosh ((x : ℂ) + y * I) ≠ 0 ∧
    (tanh ((x : ℂ) + y * I)).im = Real.sin y * Real.cos y / (Real.sinh x ^ 2 + Real.cos y ^ 2) ∧
    ‖tanh ((x : ℂ) + y * I)‖ ^ 2 = (Real.sinh x ^ 2 + Real.sin y ^ 2) / (Real.sinh x ^ 2 + Real.cos y ^ 2) ∧
    ‖1 - tanh ((x : ℂ) + y * I) ^ 2‖ = 1 / (Real.sinh x ^ 2 + Real.cos y ^ 2) ∧
    (1 - tanh ((x : ℂ) + y * I) ^ 2).re = (Real.cos y ^ 2 + Real.sinh x ^ 2 * (2 * Real.cos y ^ 2 - 1)) / (Real.sinh x ^ 2 + Real.cos y ^ 2) ^ 2 := by
  have hc : cosh ((x : ℂ) + y * I) = ⟨Real.cosh x * Real.cos y, Real.sinh x * Real.sin y⟩ := by
    rw [cosh_add, cosh_mul_I, sinh_mul_I, mk_eq_add_mul_I]; push_cast; ring
  have hs : sinh ((x : ℂ) + y * I) = ⟨Real.sinh x * Real.cos y, Real.cosh x * Real.sin y⟩ := by
    rw [sinh_add, cosh_mul_I, sinh_mul_I, mk_eq_add_mul_I]; push_cast; ring
  have e1 := Real.cosh_sq x; have e2 := Real.sin_sq_add_cos_sq y
  have p : 0 < Real.sinh x ^ 2 + Real.cos y ^ 2 := by positivity
  have n : normSq (cosh ((x : ℂ) + y * I)) = Real.sinh x ^ 2 + Real.cos y ^ 2 := by
    rw [hc, normSq_mk]; linear_combination Real.cos y ^ 2 * e1 + Real.sinh x ^ 2 * e2
  have n' : normSq (sinh ((x : ℂ) + y * I)) = Real.sinh x ^ 2 + Real.sin y ^ 2 := by
    rw [hs, normSq_mk]; linear_combination Real.sin y ^ 2 * e1 + Real.sinh x ^ 2 * e2
  have h0 : cosh ((x : ℂ) + y * I) ≠ 0 := by rw [← normSq_pos, n]; exact p
  have q : 1 - tanh ((x : ℂ) + y * I) ^ 2 = (cosh ((x : ℂ) + y * I) ^ 2)⁻¹ := by
    have := cosh_sq ((x : ℂ) + y * I); rw [tanh_eq_sinh_div_cosh]; field_simp; linear_combination this
  refine ⟨h0, ?_, ?_, ?_, ?_⟩
  · rw [tanh_eq_sinh_div_cosh, div_im, n, hs, hc, ← sub_div]; congr 1; linear_combination Real.sin y * Real.cos y * e1
  · rw [tanh_eq_sinh_div_cosh, norm_div, div_pow, ← normSq_eq_norm_sq, ← normSq_eq_norm_sq, n, n']
  · rw [q, norm_inv, norm_pow, ← normSq_eq_norm_sq, n, one_div]
  · rw [q, inv_re, map_pow, n, hc]; congr 1; rw [pow_two, mul_re]; linear_combination Real.cos y ^ 2 * e1 - Real.sinh x ^ 2 * e2

/-- `|tanh t| ≤ |t|` -/
theorem tanh_abs_le (t : ℝ) : |Real.tanh t| ≤ |t| := by
  have d (x : ℝ) : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
    have e : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
    rw [e]; convert h using 1; congr 1; linear_combination -Real.cosh_sq x
  have b (x : ℝ) : ‖1 / Real.cosh x ^ 2‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one (by positivity)]; exact one_le_pow₀ (Real.one_le_cosh x)
  have := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (d x).hasDerivWithinAt) (fun x _ => b x) (mem_univ 0) (mem_univ t)
  simpa using this

/-- The complex values of `tanh (a (r - 1/2))`. -/
def th (a : ℝ) (r : ℂ) : ℂ := tanh (a * (r - 1 / 2))

theorem sinh_bound {a x y : ℝ} (a2 : a ^ 2 ≤ 3.0801) (h : x ^ 2 + y ^ 2 ≤ 1) : Real.sinh (a * (5 / 8 * x)) ^ 2 ≤ 2.42 * (1 - y ^ 2) := by
  have x1 : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  have k1 : Real.cosh (a * (5 / 8 * x)) ^ 2 ≤ Real.exp (1.2032 * x ^ 2) := by
    refine (pow_le_pow_left₀ (Real.cosh_pos _).le (Real.cosh_le_exp_half_sq _) 2).trans ?_
    rw [← Real.exp_nat_mul]; refine Real.exp_le_exp.mpr ?_; push_cast; nlinarith [sq_nonneg x]
  have k2 : Real.exp (1.2032 * x ^ 2) ≤ 1 + x ^ 2 * (Real.exp 1.2032 - 1) := by
    have := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1.2032 : ℝ)) (sub_nonneg.mpr x1) (sq_nonneg x) (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at this
    rw [mul_comm (1.2032 : ℝ)]; linarith
  have k3 : Real.exp 1.2032 ≤ 3.42 := by
    have u1 : Real.exp 1.2032 = Real.exp 1 * Real.exp 0.2032 := by rw [← Real.exp_add]; norm_num
    have u2 : Real.exp 0.2032 ≤ 1 / 0.7968 := by
      have := Real.add_one_le_exp (-0.2032 : ℝ)
      rw [Real.exp_neg] at this
      rw [le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left this (Real.exp_pos 0.2032).le
      rw [mul_inv_cancel₀ (Real.exp_pos _).ne'] at this
      linarith
    rw [u1]
    calc _ ≤ 2.7182818286 * (1 / 0.7968) := mul_le_mul Real.exp_one_lt_d9.le u2 (Real.exp_pos _).le (by norm_num)
      _ ≤ _ := by norm_num
  have := Real.cosh_sq (a * (5 / 8 * x))
  nlinarith [mul_le_mul_of_nonneg_left (sub_le_sub_right k3 1) (sq_nonneg x)]

theorem sech_num {s C : ℝ} (s0 : 0 ≤ s) (c2 : 0.6137 ≤ C) (c3 : C ≤ 1) (m : s ≤ 2.42 - 5.586 * (1 - C)) : 29 / 100 * (s + C) ^ 2 ≤ C + s * (2 * C - 1) := by
  have h1 := mul_nonneg s0 (sub_nonneg.mpr m)
  have h2 := mul_nonneg (sub_nonneg.mpr m) (by linarith : 0 ≤ 0.2818 - 0.19994 * (1 - C))
  have h3 := mul_nonneg (sub_nonneg.mpr c3) (sub_nonneg.mpr c2)
  linarith

theorem im_num {s c p u : ℝ} (p0 : 0 ≤ p) (hu : u ≤ 1.755 * p) (c0 : 0.7834 ≤ c) (s0 : 0 ≤ s) : u * c ≤ 9 / 4 * p * (s + c ^ 2) := by
  have c' : 0 ≤ c := by linarith
  have h1 := mul_le_mul_of_nonneg_right hu c'
  have h2 := mul_nonneg p0 (mul_nonneg c' (sub_nonneg.mpr c0))
  have h3 := mul_nonneg p0 s0; have h4 := mul_nonneg p0 c'
  linarith

/-- What the bounds use of `θ = tanh (a (r - 1/2))` on the ellipse. -/
theorem th_ellipse {a : ℝ} (a0 : 0 < a) (a1 : a ≤ 1.755) {r : ℂ} (hr : r ∈ ellipse 0 1 2) : cosh (a * (r - 1 / 2)) ≠ 0 ∧
    29 / 100 ≤ (1 - th a r ^ 2).re ∧ ‖1 - th a r ^ 2‖ ≤ 163 / 100 ∧ ‖th a r‖ ≤ 1 ∧ 0 ≤ r.im * (th a r).im ∧ |(th a r).im| ≤ 9 / 4 * |r.im| ∧ |r.im| ≤ 3 / 8 := by
  obtain ⟨x, y, h, hx, hy⟩ := hr
  have hx : r.re = 1 / 2 + 5 / 8 * x := by rw [hx, major]; norm_num
  have hy : r.im = 3 / 8 * y := by rw [hy, minor]; norm_num
  have e : (a : ℂ) * (r - 1 / 2) = ((a * (5 / 8 * x) : ℝ) : ℂ) + ((a * r.im : ℝ) : ℂ) * I := by
    apply Complex.ext <;> simp [hx]
  have y1 : y ^ 2 ≤ 1 := by nlinarith [sq_nonneg x]
  have ys : |y| ≤ 1 := abs_le_one_iff_mul_self_le_one.mpr (by nlinarith)
  have s3 : |r.im| ≤ 3 / 8 := by rw [hy, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 8)]; linarith
  have a2 : a ^ 2 ≤ 3.0801 := by nlinarith
  have Y2 : (a * r.im) ^ 2 ≤ 0.4332 * y ^ 2 := by rw [hy]; nlinarith [sq_nonneg y]
  have cl := Real.one_sub_sq_div_two_le_cos (x := a * r.im)
  have c0 : 0.7834 ≤ Real.cos (a * r.im) := by linarith
  have c1 := Real.cos_le_one (a * r.im)
  have cs : 1 - 0.4332 * y ^ 2 ≤ Real.cos (a * r.im) ^ 2 := by nlinarith [sq_nonneg (a * r.im)]
  have c2 : 0.6137 ≤ Real.cos (a * r.im) ^ 2 := by nlinarith
  have c3 : Real.cos (a * r.im) ^ 2 ≤ 1 := by nlinarith
  have sc := Real.sin_sq_add_cos_sq (a * r.im)
  -- the bound of `sinh²`
  have S := sinh_bound a2 h
  obtain ⟨f0, f1, f2, f3, f4⟩ := tanh_facts (a * (5 / 8 * x)) (a * r.im) (by linarith)
  have S0 := sq_nonneg (Real.sinh (a * (5 / 8 * x)))
  rw [th, e]
  generalize Real.sinh (a * (5 / 8 * x)) ^ 2 = s at *
  have N : 0 < s + Real.cos (a * r.im) ^ 2 := by linarith
  have sn := Real.abs_sin_le_abs (x := a * r.im)
  refine ⟨f0, ?_, ?_, ?_, ?_, ?_, s3⟩
  · rw [f4, le_div_iff₀ (by positivity)]
    generalize Real.cos (a * r.im) ^ 2 = C at *
    exact sech_num S0 c2 c3 (by linarith)
  · rw [f3, div_le_iff₀ N]; linarith
  · refine (sq_le_one_iff₀ (norm_nonneg _)).mp ?_
    rw [f2, div_le_one N]; linarith
  · rw [f1, ← mul_div_assoc]
    refine div_nonneg ?_ N.le
    rw [← mul_assoc]
    refine mul_nonneg ?_ (by linarith)
    have t : |a * r.im| ≤ 1 := by rw [abs_mul, abs_of_pos a0]; nlinarith [abs_nonneg r.im]
    have pi := Real.two_le_pi
    rcases le_total 0 r.im with q | q
    · exact mul_nonneg q (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg a0.le q) (by linarith [(abs_le.mp t).2]))
    · exact mul_nonneg_of_nonpos_of_nonpos q (Real.sin_nonpos_of_nonpos_of_neg_pi_le (mul_nonpos_of_nonneg_of_nonpos a0.le q) (by linarith [(abs_le.mp t).1]))
  · rw [f1, abs_div, abs_of_pos N, div_le_iff₀ N, abs_mul, abs_of_pos (by linarith : 0 < Real.cos (a * r.im))]
    rw [abs_mul, abs_of_pos a0] at sn
    have p := abs_nonneg r.im
    have : |Real.sin (a * r.im)| ≤ 1.755 * |r.im| := sn.trans (mul_le_mul_of_nonneg_right a1 p)
    exact im_num p this c0 S0

end Bolza.PaperSkeleton.IntegratedChart.LengthMap

#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.tanh_abs_le
#print axioms Bolza.PaperSkeleton.IntegratedChart.LengthMap.th_ellipse
