/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalReciprocalDisk

open Metric
open scoped ComplexConjugate

/-- The positive denominator in the inverse circle formula when the disk
avoids the reciprocal pole. -/
def diskPower (a : ℂ) (r : ℝ) : ℝ := Complex.normSq a - r ^ 2

theorem diskPower_pos {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : r < ‖a‖) : 0 < diskPower a r := by
  rw [diskPower, ← Complex.sq_norm]
  nlinarith only [mul_pos (sub_pos.mpr ha) (add_pos (hr.trans ha) hr)]

/-- Completion of the square for the image of a circle under reciprocity. -/
private theorem diskPower_identity (a w : ℂ) (r : ℝ) :
    Complex.normSq ((diskPower a r : ℂ) * w - conj a) - r ^ 2 =
      diskPower a r * (Complex.normSq (1 - a * w) - r ^ 2 * Complex.normSq w) := by
  simp only [diskPower, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im,
    Complex.one_re, Complex.one_im]
  ring

private theorem reciprocal_norm_mul (a w : ℂ) (hw : w ≠ 0) :
    ‖1 / w - a‖ * ‖w‖ = ‖1 - a * w‖ := by
  rw [← norm_mul, sub_mul, div_mul_cancel₀ _ hw]

private theorem scaled_inverse_center_norm (a w : ℂ) (D : ℝ) (hD : 0 < D) :
    ‖w - conj a / (D : ℂ)‖ * D = ‖(D : ℂ) * w - conj a‖ := by
  have hc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
  have h : (w - conj a / (D : ℂ)) * (D : ℂ) = (D : ℂ) * w - conj a := by
    rw [sub_mul, div_mul_cancel₀ _ hc, mul_comm w]
  rw [← h, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]

private theorem norm_bound_iff_power_bound (a w : ℂ) (r : ℝ) (hr : 0 < r) :
    ‖1 - a * w‖ ≤ r * ‖w‖ ↔
      Complex.normSq (1 - a * w) - r ^ 2 * Complex.normSq w ≤ 0 := by
  rw [sub_nonpos, ← Complex.sq_norm, ← Complex.sq_norm, ← mul_pow]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr.le (norm_nonneg _))).symm

theorem inverse_mem_closedBall_iff {a w : ℂ} {r : ℝ} (hr : 0 < r) (ha : r < ‖a‖) (hw : w ≠ 0) :
    1 / w ∈ closedBall a r ↔
      w ∈ closedBall (conj a / (diskPower a r : ℂ)) (r / diskPower a r) := by
  have hD := diskPower_pos hr ha
  simp only [mem_closedBall, dist_eq_norm]
  rw [le_div_iff₀ hD, scaled_inverse_center_norm _ _ _ hD]
  have h₀ : ‖1 / w - a‖ ≤ r ↔ ‖1 - a * w‖ ≤ r * ‖w‖ := by
    rw [← reciprocal_norm_mul a w hw]
    exact ⟨fun h => mul_le_mul_of_nonneg_right h (norm_nonneg w),
      fun h => le_of_mul_le_mul_right h (norm_pos_iff.mpr hw)⟩
  have h₁ : ‖(diskPower a r : ℂ) * w - conj a‖ ≤ r ↔
      Complex.normSq ((diskPower a r : ℂ) * w - conj a) - r ^ 2 ≤ 0 := by
    rw [sub_nonpos, ← Complex.sq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) hr.le).symm
  rw [h₀, norm_bound_iff_power_bound _ _ _ hr, h₁, diskPower_identity]
  exact ⟨mul_nonpos_of_nonneg_of_nonpos hD.le,
    fun h => le_of_not_gt (fun hh => (not_le_of_gt (mul_pos hD hh)) h)⟩

theorem zero_notMem_disk_of_radius_lt_norm {a : ℂ} {r : ℝ} (ha : r < ‖a‖) :
    (0 : ℂ) ∉ closedBall a r := by
  simpa only [mem_closedBall, dist_eq_norm, zero_sub, norm_neg, not_le] using ha

theorem zero_notMem_inverse_disk {a : ℂ} {r : ℝ} (hr : 0 < r) (ha : r < ‖a‖) :
    (0 : ℂ) ∉ closedBall (conj a / (diskPower a r : ℂ)) (r / diskPower a r) := by
  have h := diskPower_pos hr ha
  apply zero_notMem_disk_of_radius_lt_norm
  rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
  exact (div_lt_div_iff_of_pos_right h).mpr ha

end Bolza.CutMeshPlanarNormalReciprocalDisk
