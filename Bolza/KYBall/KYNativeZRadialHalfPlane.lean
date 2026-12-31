/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZEllipseDisk

/-! The product and shift caps place the translated radial quotient in the right half-plane. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZRadialHalfPlane

open Complex
open scoped ComplexConjugate
open KYNativeZEllipseDisk (root)
open private analyticAt_root from Bolza.KYBall.KYNativeZEllipseDisk

theorem radial_re_pos {χ : ℝ} {x e : ℂ} (hχ : 0 < χ) (h : ‖x‖ + ‖e‖ < 1) :
    0 < (((χ : ℂ) * (1 - x)) / (1 + x - e)).re := by
  let d : ℂ := 1 + x - e
  have hId : ((1 - x) * conj d).re = 1 - ‖x‖ ^ 2 - ((1 - x) * conj e).re := by
    rw [← normSq_eq_norm_sq]
    simp only [d, normSq_apply, mul_re, conj_re, conj_im, add_re, sub_re, add_im, sub_im,
      one_re, one_im]
    ring
  have hNorm : ‖(1 : ℂ) - x‖ ≤ 1 + ‖x‖ := by
    simpa only [norm_one] using norm_sub_le (1 : ℂ) x
  have hErr : ((1 - x) * conj e).re ≤ (1 + ‖x‖) * ‖e‖ := by
    apply (re_le_norm _).trans
    rw [norm_mul, norm_conj]
    exact mul_le_mul_of_nonneg_right hNorm (norm_nonneg e)
  have hProduct := mul_pos (by positivity : 0 < 1 + ‖x‖)
    (by linarith only [h] : 0 < 1 - ‖x‖ - ‖e‖)
  have hNum : 0 < ((1 - x) * conj d).re := by
    nlinarith only [hId, hErr, hProduct]
  have hD : d ≠ 0 := by
    intro he
    simp [he] at hNum
  have hDiv : 0 < ((1 - x) / d).re := by
    rw [div_re, ← add_div]
    apply div_pos _ (normSq_pos.mpr hD)
    simpa only [mul_re, conj_re, conj_im, mul_neg, sub_neg_eq_add] using hNum
  change 0 < (((χ : ℂ) * (1 - x)) / d).re
  rw [mul_div_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
  exact mul_pos hχ hDiv

/-- The principal radial square root is analytic at every point admitted
by the strict product and shift bound. -/
theorem principalRoot_analyticAt {χ : ℝ} {x e : ℂ → ℂ} {p : ℂ} (hχ : 0 < χ)
    (hx : AnalyticAt ℂ x p) (he : AnalyticAt ℂ e p) (h : ‖x p‖ + ‖e p‖ < 1) :
    AnalyticAt ℂ (fun u => root (((χ : ℂ) * (1 - x u)) / (1 + x u - e u))) p := by
  have hRe := radial_re_pos hχ h
  have hd : 1 + x p - e p ≠ 0 := by
    intro hz
    simp [hz] at hRe
  have hNum : AnalyticAt ℂ (fun u => (χ : ℂ) * (1 - x u)) p :=
    analyticAt_const.mul (analyticAt_const.sub hx)
  have hDen : AnalyticAt ℂ (fun u => 1 + x u - e u) p := (analyticAt_const.add hx).sub he
  exact analyticAt_root (hNum.div hDen hd) hRe

end Bolza.KYBall.KYNativeZRadialHalfPlane

#print axioms Bolza.KYBall.KYNativeZRadialHalfPlane.radial_re_pos
#print axioms Bolza.KYBall.KYNativeZRadialHalfPlane.principalRoot_analyticAt
