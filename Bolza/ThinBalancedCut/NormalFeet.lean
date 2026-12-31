/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermi
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.NormalFeet
open scoped UpperHalfPlane
open ThinPartFermi

private theorem radial_euclidean_sq (ell r t : ℝ) :
    (lift ell (r, t)).re ^ 2 + (lift ell (r, t)).im ^ 2 = scale ell t ^ 2 := by
  rw [lift_re, lift_im]
  dsimp [x, y]
  rw [Real.tanh_eq_sinh_div_cosh]
  have hcosh : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  field_simp [hcosh]
  linear_combination -(scale ell t) ^ 2 * Real.cosh_sq_sub_sinh_sq r

private theorem cosh_dist_axis (ell r t s : ℝ) :
    Real.cosh (dist (lift ell (r, t)) (lift ell (0, s))) =
      Real.cosh r * (1 + (scale ell t - scale ell s) ^ 2 /
        (2 * scale ell t * scale ell s)) := by
  have hzero : (lift ell (0, s)).re = 0 := by simp [lift_re, x]
  have him : (lift ell (0, s)).im = scale ell s := by simp [lift_im, y]
  rw [UpperHalfPlane.cosh_dist', hzero, sub_zero, him, radial_euclidean_sq, lift_im]
  dsimp [y]
  have ht : scale ell t ≠ 0 := (Real.exp_pos (ell * t)).ne'
  have hs : scale ell s ≠ 0 := (Real.exp_pos (ell * s)).ne'
  have hr : Real.cosh r ≠ 0 := (Real.cosh_pos r).ne'
  field_simp [ht, hs, hr]
  <;> ring

/-- A radial segment to the vertical axis has length exactly the absolute radius. -/
theorem radial_foot_dist (ell r t : ℝ) :
    dist (lift ell (r, t)) (lift ell (0, t)) = |r| := by
  apply Real.cosh_strictMonoOn.injOn dist_nonneg (abs_nonneg _)
  rw [cosh_dist_axis, Real.cosh_abs]
  norm_num

/-- The foot with the same angular coordinate minimizes distance to the entire axis. -/
theorem radial_foot_min (ell r t s : ℝ) :
    |r| ≤ dist (lift ell (r, t)) (lift ell (0, s)) := by
  apply (Real.cosh_strictMonoOn.le_iff_le (abs_nonneg _) dist_nonneg).mp
  rw [Real.cosh_abs, cosh_dist_axis]
  have ht : 0 < scale ell t := Real.exp_pos _
  have hs : 0 < scale ell s := Real.exp_pos _
  have hn : 0 ≤ (scale ell t - scale ell s) ^ 2 / (2 * scale ell t * scale ell s) :=
    div_nonneg (sq_nonneg _) (by positivity)
  exact le_mul_of_one_le_right (Real.cosh_pos r).le (by linarith)

theorem radial_foot_unique (ell r t s : ℝ) (hell : ell ≠ 0)
    (h : dist (lift ell (r, t)) (lift ell (0, s)) = |r|) : s = t := by
  have he := cosh_dist_axis ell r t s
  rw [h, Real.cosh_abs] at he
  have hzero : (scale ell t - scale ell s) ^ 2 = 0 := by
    have ht : 0 < scale ell t := Real.exp_pos _
    have hs : 0 < scale ell s := Real.exp_pos _
    have hd : 0 < 2 * scale ell t * scale ell s := by positivity
    have hcosh : 0 < Real.cosh r := Real.cosh_pos r
    have hq : 1 = 1 + (scale ell t - scale ell s) ^ 2 /
        (2 * scale ell t * scale ell s) := by
      apply mul_left_cancel₀ hcosh.ne'
      rwa [mul_one]
    have hd0 : (scale ell t - scale ell s) ^ 2 /
        (2 * scale ell t * scale ell s) = 0 := by linarith
    exact (div_eq_zero_iff.mp hd0).resolve_right hd.ne'
  have hscale : scale ell t = scale ell s := sub_eq_zero.mp (sq_eq_zero_iff.mp hzero)
  have ht := Real.exp_injective hscale
  exact (mul_left_cancel₀ hell ht).symm

end Bolza.ThinBalancedCut.NormalFeet
