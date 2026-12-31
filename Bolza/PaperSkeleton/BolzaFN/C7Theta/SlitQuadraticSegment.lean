/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticRadius
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticSegment

open Complex Set
open SlitQuadraticCover (point)
open SlitQuadraticRadius (im_point_first normSq_point_first)

def angle (w : ℂ) : ℂ := w / (‖w‖ : ℂ)

theorem angle_normSq {w : ℂ} (hw : w ≠ 0) : normSq (angle w) = 1 := by
  rw [normSq_eq_norm_sq, angle, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg w), div_self (norm_ne_zero_iff.mpr hw), one_pow]

theorem radius_mul_angle {w : ℂ} (hw : w ≠ 0) : (‖w‖ : ℂ) * angle w = w :=
  mul_div_cancel₀ _ (ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))

theorem im_point_angle (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    (point (a : ℂ) w).1.im = a * (‖w‖ - ‖w‖⁻¹) * (angle w).im / 2 :=
  (congrArg (fun z : ℂ => (point (a : ℂ) z).1.im) (radius_mul_angle hw).symm).trans
    (im_point_first a ‖w‖ (angle_normSq hw))

theorem normSq_point_angle (a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    normSq (point (a : ℂ) w).1 =
      a ^ 2 * ((angle w).re ^ 2 + ((‖w‖ - ‖w‖⁻¹) / 2) ^ 2) :=
  (congrArg (fun z : ℂ => normSq (point (a : ℂ) z).1) (radius_mul_angle hw).symm).trans
    (normSq_point_first a ‖w‖ (norm_ne_zero_iff.mpr hw) (angle_normSq hw))

private theorem angle_unit {w : ℂ} (hw : w ≠ 0) :
    (angle w).re ^ 2 + (angle w).im ^ 2 = 1 := by
  simpa only [normSq_apply, pow_two] using angle_normSq hw

private theorem real_segment_of_unit {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w ≠ 0) (hr : ‖w‖ = 1) :
    ∃ t ∈ Icc (-a) a, (point (a : ℂ) w).1 = (t : ℂ) := by
  let q := (point (a : ℂ) w).1
  have hIm : q.im = 0 := by
    change (point (a : ℂ) w).1.im = 0
    rw [im_point_angle a hw, hr, inv_one, sub_self, mul_zero, zero_mul, zero_div]
  have hNorm : normSq q = a ^ 2 * (angle w).re ^ 2 := by
    change normSq (point (a : ℂ) w).1 = _
    simp only [normSq_point_angle a hw, hr, inv_one, sub_self, zero_div, zero_pow two_ne_zero, add_zero]
  have hle : (angle w).re ^ 2 ≤ 1 := by nlinarith only [angle_unit hw, sq_nonneg (angle w).im]
  have hN : normSq q ≤ a ^ 2 := by
    rw [hNorm]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hle (sq_nonneg a)
  have hSq : q.re ^ 2 ≤ a ^ 2 := by
    simpa only [normSq_apply, hIm, zero_mul, add_zero, pow_two] using hN
  refine ⟨q.re, abs_le.mp (abs_le_of_sq_le_sq hSq ha.le), ?_⟩
  change q = (q.re : ℂ)
  exact Complex.ext rfl (by simpa only [ofReal_im] using hIm)

private theorem radius_one_of_radial_zero {r : ℝ} (hr : 0 ≤ r) (hne : r ≠ 0)
    (h : r - r⁻¹ = 0) : r = 1 := by
  have he : r * r = 1 := by
    calc
      _ = r * r⁻¹ := congrArg (r * ·) (sub_eq_zero.mp h)
      _ = 1 := mul_inv_cancel₀ hne
  have hp : (r - 1) * (r + 1) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (by linarith only [hr]))

private theorem unit_of_real_segment {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w ≠ 0) {t : ℝ}
    (ht : t ∈ Icc (-a) a) (he : (point (a : ℂ) w).1 = (t : ℂ)) : ‖w‖ = 1 := by
  let r := ‖w‖
  apply radius_one_of_radial_zero (show 0 ≤ r from norm_nonneg w) (norm_ne_zero_iff.mpr hw)
  by_contra! hrad
  have hIm : (point (a : ℂ) w).1.im = 0 := by rw [he, ofReal_im]
  have hy : (angle w).im = 0 := by
    rw [im_point_angle a hw, div_eq_zero_iff] at hIm
    have hprod := hIm.resolve_right (by norm_num : (2 : ℝ) ≠ 0)
    exact (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero ha.ne' hrad)
  have hRe : (angle w).re ^ 2 = 1 := by simpa only [hy, zero_pow two_ne_zero, add_zero] using angle_unit hw
  have hSmall : normSq (point (a : ℂ) w).1 ≤ a ^ 2 := by
    rw [he, normSq_eq_norm_sq, norm_real, Real.norm_eq_abs]
    exact (sq_le_sq₀ (abs_nonneg _) ha.le).mpr (abs_le.mpr ht)
  have hPos : 0 < a ^ 2 * ((r - r⁻¹) / 2) ^ 2 :=
    mul_pos (sq_pos_of_pos ha) (sq_pos_of_ne_zero (div_ne_zero hrad two_ne_zero))
  rw [normSq_point_angle a hw, hRe] at hSmall
  change 0 < a ^ 2 * ((‖w‖ - ‖w‖⁻¹) / 2) ^ 2 at hPos
  nlinarith only [hSmall, hPos]

/-- The unit circle is the whole lift of the segment between the two
branch points in the quadratic-cover parameter. -/
theorem norm_one_iff_real_segment {a : ℝ} (ha : 0 < a) {w : ℂ} (hw : w ≠ 0) :
    ‖w‖ = 1 ↔ ∃ t ∈ Icc (-a) a, (point (a : ℂ) w).1 = (t : ℂ) := by
  refine ⟨real_segment_of_unit ha hw, ?_⟩
  rintro ⟨t, ht, he⟩
  exact unit_of_real_segment ha hw ht he

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticSegment
