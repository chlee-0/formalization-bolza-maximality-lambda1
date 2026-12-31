/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley
public import Bolza.ThinPartCayleySchwarz

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.Straightening.AnnulusDiskDilation

open Set Metric
open scoped UpperHalfPlane Topology

/-- The real disk automorphism that fixes the two ends of the vertical axis. -/
def diskShift (r : ℝ) (z : ℂ) : ℂ := (z - (r : ℂ)) / (1 - (r : ℂ) * z)

private theorem denominator_ne {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - (r : ℂ) * z ≠ 0 := by
  have hn : ‖(r : ℂ) * z‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg r) hz).trans_lt hr
  intro he
  rw [← sub_eq_zero.mp he, norm_one] at hn
  exact (lt_irrefl _) hn

private theorem normSq_difference (r : ℝ) (z : ℂ) :
    Complex.normSq (1 - (r : ℂ) * z) - Complex.normSq (z - (r : ℂ)) =
      (1 - r ^ 2) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
  ring

private theorem one_sub_normSq_shift {r : ℝ} (hr : |r| < 1) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    1 - ‖diskShift r z‖ ^ 2 =
      (1 - r ^ 2) * (1 - ‖z‖ ^ 2) / Complex.normSq (1 - (r : ℂ) * z) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, diskShift, Complex.normSq_div,
    ← normSq_difference]
  have hn := (Complex.normSq_pos.mpr (denominator_ne hr hz)).ne'
  rw [sub_div, div_self hn]

private theorem one_sub_sq_pos {r : ℝ} (hr : |r| < 1) : 0 < 1 - r ^ 2 := by
  obtain ⟨ha, hb⟩ := abs_lt.mp hr
  nlinarith only [mul_pos (show 0 < 1 + r by linarith) (show 0 < 1 - r by linarith)]

theorem diskShift_closed {r : ℝ} (hr : |r| < 1) :
    MapsTo (diskShift r) (closedBall (0 : ℂ) 1) (closedBall 0 1) := by
  intro z hz
  have hz' := mem_closedBall_zero_iff.mp hz
  have h := one_sub_normSq_shift hr hz'
  have hnon : 0 ≤ 1 - ‖z‖ ^ 2 := by
    nlinarith only [mul_nonneg (show 0 ≤ 1 - ‖z‖ by linarith)
      (show 0 ≤ 1 + ‖z‖ by linarith [norm_nonneg z])]
  have hden := (Complex.normSq_pos.mpr (denominator_ne hr hz')).le
  have hp := div_nonneg (mul_nonneg (one_sub_sq_pos hr).le hnon) hden
  apply mem_closedBall_zero_iff.mpr
  by_contra! hn
  nlinarith only [h, hp, mul_pos (show 0 < ‖diskShift r z‖ - 1 by linarith)
    (show 0 < ‖diskShift r z‖ + 1 by linarith [norm_nonneg (diskShift r z)])]

theorem diskShift_sphere {r : ℝ} (hr : |r| < 1) :
    MapsTo (diskShift r) (sphere (0 : ℂ) 1) (sphere 0 1) := by
  intro z hz
  have hn := mem_sphere_zero_iff_norm.mp hz
  have he := one_sub_normSq_shift hr hn.le
  rw [hn, one_pow, sub_self, mul_zero, zero_div] at he
  apply mem_sphere_zero_iff_norm.mpr
  have hright : 0 < ‖diskShift r z‖ + 1 := by linarith [norm_nonneg (diskShift r z)]
  have hprod : (‖diskShift r z‖ - 1) * (‖diskShift r z‖ + 1) = 0 := by nlinarith only [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hright.ne')

theorem diskShift_open {r : ℝ} (hr : |r| < 1) :
    MapsTo (diskShift r) (ball (0 : ℂ) 1) (ball 0 1) := by
  intro z hz
  have hn := mem_ball_zero_iff.mp hz
  have he := one_sub_normSq_shift hr hn.le
  have hnum : 0 < 1 - ‖z‖ ^ 2 := by
    nlinarith only [mul_pos (show 0 < 1 - ‖z‖ by linarith)
      (show 0 < 1 + ‖z‖ by linarith [norm_nonneg z])]
  have hp := div_pos (mul_pos (one_sub_sq_pos hr) hnum)
    (Complex.normSq_pos.mpr (denominator_ne hr hn.le))
  apply mem_ball_zero_iff.mpr
  by_contra! hn'
  nlinarith only [he, hp, mul_nonneg (show 0 ≤ ‖diskShift r z‖ - 1 by linarith)
    (show 0 ≤ ‖diskShift r z‖ + 1 by linarith [norm_nonneg (diskShift r z)])]

theorem diskShift_leftInverse {r : ℝ} (hr : |r| < 1) {z : ℂ}
    (hz : z ∈ closedBall (0 : ℂ) 1) : diskShift (-r) (diskShift r z) = z := by
  have hd := denominator_ne hr (mem_closedBall_zero_iff.mp hz)
  have hd' : 1 - z * (r : ℂ) ≠ 0 := by simpa only [mul_comm z (r : ℂ)] using hd
  have hr' : |-r| < 1 := by rwa [abs_neg]
  have he := denominator_ne hr' (mem_closedBall_zero_iff.mp (diskShift_closed hr hz))
  have h := (div_eq_iff he).mpr (show diskShift r z - ((-r : ℝ) : ℂ) =
      z * (1 - ((-r : ℝ) : ℂ) * diskShift r z) by
    rw [Complex.ofReal_neg, diskShift]
    field_simp [hd, hd']
    <;> ring)
  exact h

theorem diskShift_bijOn {r : ℝ} (hr : |r| < 1) :
    BijOn (diskShift r) (closedBall (0 : ℂ) 1) (closedBall 0 1) := by
  have hr' : |-r| < 1 := by rwa [abs_neg]
  refine ⟨diskShift_closed hr, fun z hz w hw he => ?_, fun z hz => ?_⟩
  · exact (diskShift_leftInverse hr hz).symm.trans
      ((congrArg (diskShift (-r)) he).trans (diskShift_leftInverse hr hw))
  · exact ⟨diskShift (-r) z, diskShift_closed hr' hz, by
      simpa only [neg_neg] using diskShift_leftInverse hr' hz⟩

theorem diskShift_continuousOn {r : ℝ} (hr : |r| < 1) :
    ContinuousOn (diskShift r) (closedBall (0 : ℂ) 1) := by
  unfold diskShift
  exact (continuous_id.sub continuous_const).continuousOn.div
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
    (fun z hz => denominator_ne hr (mem_closedBall_zero_iff.mp hz))

theorem diskShift_neg_one {r : ℝ} (hr : |r| < 1) : diskShift r (-1) = -1 := by
  unfold diskShift
  apply (div_eq_iff (denominator_ne hr (by simp))).mpr
  ring

theorem diskShift_one {r : ℝ} (hr : |r| < 1) : diskShift r 1 = 1 := by
  unfold diskShift
  apply (div_eq_iff (denominator_ne hr (by simp))).mpr
  ring

/-- The real disk shift agrees with the indicated dilation in the upper
half-plane. -/
theorem diskShift_cayley {r : ℝ} (hr : |r| < 1) (z : ℍ) :
    diskShift r (ThinPartCayleySchwarz.toDisk UpperHalfPlane.I z) =
      ThinPartCayleySchwarz.toDisk UpperHalfPlane.I
        (((1 - r) / (1 + r) : ℝ) * (z : ℂ)) := by
  obtain ⟨h₀, h₁⟩ := abs_lt.mp hr
  have h := TauCeti.sub_ofReal_div_one_sub_ofReal_mul_sub_I_div_add_I z.im_pos h₀ h₁
  simpa only [diskShift, ThinPartCayleySchwarz.toDisk, UpperHalfPlane.coe_I,
    Complex.conj_I, sub_neg_eq_add, mul_comm (z : ℂ)] using h

end Bolza.PaperSkeleton.Straightening.AnnulusDiskDilation
