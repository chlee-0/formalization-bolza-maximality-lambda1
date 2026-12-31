/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZDiskUniform
import Bolza.KYBall.OctagonTriangleReadout

/-! Select the forward disk value on the reflected marked triangle. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDiskPhase

open Complex Set
open scoped UpperHalfPlane
open KYNativeZChart (branch disk disk_sq length)
open KYNativeZDiskUniform (lower_deviation upper_deviation lower_norm)
open KYInverseSchwarzRows (lowerEuler upperEuler squareInverse)
open ThinPartCayleySchwarz (toDisk)
open OctagonTriangleInteriors (reflectedRegion)
open KleinOctagonSquare (triangle)
open KleinDiskCoframe (diskPoint diskToKlein)
open OctagonKleinCayley (reflectedLift cayley_reflectedLift)
open KleinOctagonMirrorBijection (triangle_d_pos)
open private liftPoint liftPoint_bijective from Bolza.KYBall.OctagonTriangleReadout
open private diskPoint_readout from Bolza.KYBall.KleinDiskCoframe

private theorem ratio_deviation {w : ℂ} (hw : ‖w‖ ≤ (9 / 125 : ℝ)) :
    ‖upperEuler w / lowerEuler w - 1‖ ≤ (2 / 9 : ℝ) := by
  have hL := lower_norm hw
  have hPos : 0 < ‖lowerEuler w‖ := by linarith only [hL]
  have hNe := norm_ne_zero_iff.mp hPos.ne'
  rw [div_sub_one hNe, norm_div]
  apply (div_le_iff₀ hPos).2
  have h := norm_sub_le (upperEuler w - 1) (lowerEuler w - 1)
  rw [sub_sub_sub_cancel_right] at h
  linarith only [h, lower_deviation hw, upper_deviation hw, hL]

theorem disk_re_pos {c q t : ℝ} (hc : 0 < c) (hq : q ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : 0 < (disk c q t).re := by
  let b : ℂ := 1 + I * (t : ℂ)
  let a : ℂ := b ^ (2⁻¹ : ℂ)
  have hb : b.re = 1 := by simp [b]
  have hbNe : b ≠ 0 := by
    intro h
    rw [h, zero_re] at hb
    norm_num at hb
  have ha₂ : a ^ 2 = b := Complex.cpow_nat_inv_pow b (by decide : (2 : ℕ) ≠ 0)
  have haRe : 0 ≤ a.re := by
    have hExp : a = exp (log b / 2) := by
      unfold a
      rw [Complex.cpow_def_of_ne_zero hbNe, div_eq_mul_inv]
    rw [hExp, exp_re]
    apply mul_nonneg (Real.exp_pos _).le
    apply Real.cos_nonneg_of_mem_Icc
    simp only [div_ofNat_im, log_im]
    exact ⟨by linarith [neg_pi_lt_arg b], by linarith [arg_le_pi b]⟩
  have haRe₁ : 1 ≤ a.re := by
    have h := congrArg Complex.re ha₂
    rw [pow_two, mul_re, hb] at h
    apply (sq_le_sq₀ (by norm_num) haRe).mp
    nlinarith only [h, sq_nonneg a.im]
  have haNorm : ‖a‖ ≤ (3 / 2 : ℝ) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [← norm_pow, ha₂]
    have hn := norm_add_le (1 : ℂ) (I * (t : ℂ))
    rw [norm_one, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.1] at hn
    change ‖1 + I * (t : ℂ)‖ ≤ _
    linarith only [hn, ht.2]
  let w := branch q t ^ 4
  let R := upperEuler w / lowerEuler w
  have hR : ‖R - 1‖ ≤ (2 / 9 : ℝ) :=
    ratio_deviation (KYNativeZGaussGeometry.argument_norm_le (Ioo_subset_Icc_self hq) ht)
  have hErr : ‖a * (R - 1)‖ ≤ (1 / 3 : ℝ) := by
    rw [norm_mul]
    exact (mul_le_mul haNorm hR (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hReErr := (Complex.abs_re_le_norm (a * (R - 1))).trans hErr
  have hRe : 0 < (a * R).re := by
    have he : a * (R - 1) = a * R - a := by ring
    rw [he, sub_re] at hReErr
    linarith only [(abs_le.mp hReErr).1, haRe₁]
  let s := Real.sqrt (c * (1 + length q t))
  have hLength : 0 < length q t := by unfold length; positivity
  have hs : 0 < s := Real.sqrt_pos.mpr (mul_pos hc (by linarith only [hLength]))
  change 0 < ((q : ℂ) * a / (s : ℂ) * R).re
  rw [show (q : ℂ) * a / (s : ℂ) * R = ((q / s : ℝ) : ℂ) * (a * R) by
    rw [Complex.ofReal_div]
    ring]
  simpa only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero] using
    mul_pos (div_pos hq.1 hs) hRe

theorem klein_readout {c q t : ℝ} (hc : 0 < c) (hq : q ∈ Ioo (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) {z : ℍ} (hz : z ∈ reflectedRegion)
    (hSquare : squareInverse c (branch q t) = (toDisk UpperHalfPlane.I z) ^ 2) :
    disk c q t = toDisk UpperHalfPlane.I z ∧ diskToKlein (disk c q t) ∈ triangle := by
  obtain ⟨p, hp⟩ := liftPoint_bijective.2 (⟨z, hz⟩ : reflectedRegion)
  have hLift : reflectedLift p.val (triangle_d_pos p.property) = z :=
    congrArg Subtype.val hp
  have hPoint : toDisk UpperHalfPlane.I z = diskPoint p.val := by
    rw [← hLift, cayley_reflectedLift]
  have hPos : 0 < (toDisk UpperHalfPlane.I z).re := by
    rw [hPoint, diskPoint, Complex.div_ofReal_re]
    exact div_pos p.property.1 (by positivity)
  have he : disk c q t = toDisk UpperHalfPlane.I z := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((disk_sq c q t hc).trans hSquare) with h | h
    · exact h
    · have hn := congrArg Complex.re h
      rw [neg_re] at hn
      linarith only [hn, disk_re_pos hc hq ht, hPos]
  exact ⟨he, by rw [he, hPoint, (diskPoint_readout p.val (triangle_d_pos p.property)).1]
                exact p.property⟩

end Bolza.KYBall.KYNativeZDiskPhase

#print axioms Bolza.KYBall.KYNativeZDiskPhase.disk_re_pos
#print axioms Bolza.KYBall.KYNativeZDiskPhase.klein_readout
