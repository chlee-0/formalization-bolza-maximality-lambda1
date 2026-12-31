/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartUniformizingAction
public import Bolza.ThinPartFermiQuotient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.VerticalGeometry

open scoped UpperHalfPlane MatrixGroups
open ThinPartFermi ThinPartFermiQuotient ThinPartEmbeddedCollar
open ThinPartUniformizingAction

/-- Equality in the vertical distance bound characterizes a common vertical line. -/
theorem dist_eq_log_im_iff (z w : ℍ) :
    dist z w = dist (Real.log z.im) (Real.log w.im) ↔ z.re = w.re := by
  let v : ℍ := ⟨⟨0, z.im⟩, z.im_pos⟩
  let u : ℍ := ⟨⟨0, w.im⟩, w.im_pos⟩
  constructor
  · intro h
    have hv : dist v u = dist (Real.log z.im) (Real.log w.im) :=
      UpperHalfPlane.dist_of_re_eq (z := v) (w := u) rfl
    have hc := congrArg Real.cosh (h.trans hv.symm)
    rw [UpperHalfPlane.cosh_dist', UpperHalfPlane.cosh_dist'] at hc
    change ((z.re - w.re)^2 + z.im^2 + w.im^2) / (2*z.im*w.im) =
      ((0 - 0)^2 + z.im^2 + w.im^2) / (2*z.im*w.im) at hc
    have he := (div_left_inj' (show 2*z.im*w.im ≠ 0 by positivity)).mp hc
    have hs : (z.re - w.re)^2 = 0 := by linear_combination he
    exact sub_eq_zero.mp ((pow_eq_zero_iff (by norm_num : (2 : ℕ) ≠ 0)).mp hs)
  · exact UpperHalfPlane.dist_of_re_eq

theorem period_displacement_iff (ell : ℝ) (hell : 0 < ell) (z : ℍ) :
    dist z (nativeSL2 (periodMatrix ell) z) = ell ↔ z.re = 0 := by
  letI : NeZero ell := ⟨hell.ne'⟩
  rw [periodMatrix_native]
  change dist z (shift ell 1 z) = ell ↔ z.re = 0
  have hi : dist (Real.log z.im) (Real.log (shift ell 1 z).im) = ell := by
    rw [shift_im, mul_one, Real.log_mul (Real.exp_ne_zero _) z.im_ne_zero,
      Real.log_exp, Real.dist_eq, show Real.log z.im - (ell + Real.log z.im) = -ell by ring,
      abs_neg, abs_of_pos hell]
  have heq : dist z (shift ell 1 z) = ell ↔ z.re = (shift ell 1 z).re := by
    simpa only [hi] using dist_eq_log_im_iff z (shift ell 1 z)
  rw [heq]
  have hre : (shift ell 1 z).re = Real.exp ell * z.re := by
    exact (UpperHalfPlane.pos_real_re ⟨Real.exp (ell * 1), Real.exp_pos _⟩ z).trans
      (by rw [mul_one])
  rw [hre]
  have hgt : 1 < Real.exp ell := by simpa using Real.exp_lt_exp.mpr hell
  constructor
  · intro he
    have hp : (Real.exp ell - 1) * z.re = 0 := by linear_combination -he
    exact (mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hgt.ne')
  · intro hz
    simp [hz]

end Bolza.PaperSkeleton.Straightening.VerticalGeometry
