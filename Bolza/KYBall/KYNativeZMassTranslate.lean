/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinDiskCoframe
import Bolza.KYBall.OctagonTrialColumns

/-! Real Klein coordinates for the disk translation in the native mass integrand. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassTranslate

open Complex
open KleinDiskCoframe (diskToKlein)
open KleinOctagonSquare (chi)
open OctagonTrialColumns (upsilon swapZX swapDenominator trialZ trialZ_eq_polynomial)

theorem readout (z : ℂ) (hz : ‖z‖ < 1) :
    let v : ℝ := Real.sqrt (Real.sqrt 2 - 1)
    let p := swapZX (diskToKlein z)
    diskToKlein ((z - (v : ℂ)) / (1 - (v : ℂ) * z)) = (-p.1, p.2) := by
  dsimp only
  let v := Real.sqrt (Real.sqrt 2 - 1)
  let num : ℂ := z - (v : ℂ)
  let den : ℂ := 1 - (v : ℂ) * z
  change diskToKlein (num / den) = (-(swapZX (diskToKlein z)).1,
    (swapZX (diskToKlein z)).2)
  have hs : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs' : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hv₀ : 0 ≤ v := Real.sqrt_nonneg _
  have hv₂ : v ^ 2 = chi := Real.sq_sqrt (sub_nonneg.mpr hs'.le)
  have hchi : 0 < chi := sub_pos.mpr hs'
  have hchid : 1 - chi ^ 2 = 2 * chi := by unfold chi; nlinarith only [hs]
  have hv₁ : v < 1 := by
    apply (sq_lt_sq₀ hv₀ zero_le_one).mp
    rw [hv₂, one_pow]
    unfold chi
    nlinarith only [hs, hs']
  have hb : 0 < 1 + v ^ 2 := by positivity
  have hb' : 1 + v ^ 2 = Real.sqrt 2 := by rw [hv₂]; unfold chi; ring
  have hU : upsilon = 2 * v / (1 + v ^ 2) := by
    apply (sq_eq_sq₀ (show 0 ≤ upsilon from Real.sqrt_nonneg _) (by positivity)).mp
    unfold upsilon
    rw [Real.sq_sqrt (by rw [hchid]; positivity), div_pow, hb', hs, mul_pow, hv₂, hchid]
    ring
  have hc : 1 - v ^ 2 = (1 + v ^ 2) * chi := by
    rw [hb', hv₂]
    unfold chi
    nlinarith only [hs]
  have hden : den ≠ 0 := by
    intro he
    have heq : (v : ℂ) * z = 1 := by
      have h : (1 : ℂ) - (v : ℂ) * z = 0 := he
      exact (sub_eq_zero.mp h).symm
    have hn : ‖(v : ℂ) * z‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv₀]
      exact (mul_le_of_le_one_left (norm_nonneg z) hv₁.le).trans_lt hz
    simpa [heq] using hn
  let D := normSq den
  let E := normSq num
  let S := 1 + normSq z
  let X := 2 * z.re / S
  let Y := 2 * z.im / S
  have hD : 0 < D := normSq_pos.mpr hden
  have hS : 0 < S := add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg z)
  have hsum : D + E = (1 + v ^ 2) * S - 4 * v * z.re := by
    simp only [D, E, den, num, S, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im, zero_mul, mul_zero, sub_zero, add_zero]
    ring
  have hRe : (num / den).re = ((1 + v ^ 2) * z.re - v * S) / D := by
    rw [div_re, ← add_div]
    congr 1
    simp only [num, den, S, normSq_apply, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im, zero_mul, mul_zero, sub_zero, add_zero]
    ring
  have hIm : (num / den).im = (1 - v ^ 2) * z.im / D := by
    rw [div_im, ← sub_div]
    congr 1
    simp only [num, den, sub_re, sub_im, mul_re, mul_im,
      ofReal_re, ofReal_im, one_re, one_im, zero_mul, mul_zero, sub_zero, add_zero]
    ring
  have hNorm : normSq (num / den) = E / D := normSq_div _ _
  have hFactor : D + E = (1 + v ^ 2) * S * (1 - upsilon * X) := by
    rw [hsum, hU]
    unfold X
    field_simp [hb.ne', hS.ne'] <;> ring
  have hF : 1 - upsilon * X ≠ 0 := by
    intro he
    have hn : 0 < D + E := add_pos_of_pos_of_nonneg hD (normSq_nonneg _)
    rw [hFactor, he, mul_zero] at hn
    exact (lt_irrefl 0) hn
  have hReadout : 1 + E / D = (1 + v ^ 2) * S * (1 - upsilon * X) / D := by
    rw [← hFactor, add_div, div_self hD.ne']
  change (2 * (num / den).re / (1 + normSq (num / den)),
    2 * (num / den).im / (1 + normSq (num / den))) =
      (-((upsilon - X) / (1 - upsilon * X)), chi * Y / (1 - upsilon * X))
  rw [hRe, hIm, hNorm, hReadout, hc]
  have hX : (1 + v ^ 2) * S * (upsilon - X) =
      2 * v * S - 2 * (1 + v ^ 2) * z.re := by
    rw [hU]
    unfold X
    field_simp [hb.ne', hS.ne'] <;> ring
  apply Prod.ext
  · change _ = -((upsilon - X) / (1 - upsilon * X))
    have hsign : (1 + v ^ 2) * z.re - v * S =
        -((1 + v ^ 2) * S * (upsilon - X)) / 2 := by linarith only [hX]
    rw [hsign]
    field_simp [hD.ne', hb.ne', hS.ne', hF] <;> ring
  · change _ = chi * Y / (1 - upsilon * X)
    unfold Y
    field_simp [hD.ne', hb.ne', hS.ne', hF] <;> ring

theorem trialZ_readout (z : ℂ) (hz : ‖z‖ < 1) :
    let v : ℝ := Real.sqrt (Real.sqrt 2 - 1)
    trialZ (diskToKlein ((z - (v : ℂ)) / (1 - (v : ℂ) * z))) =
      trialZ (swapZX (diskToKlein z)) := by
  dsimp only
  rw [readout z hz, trialZ_eq_polynomial, trialZ_eq_polynomial]
  have h2 (x : ℝ) : (-x) ^ 2 = x ^ 2 := by ring
  have h4 (x : ℝ) : (-x) ^ 4 = x ^ 4 := by ring
  simp only [Prod.fst, Prod.snd, h2, h4]

end Bolza.KYBall.KYNativeZMassTranslate

#print axioms Bolza.KYBall.KYNativeZMassTranslate.readout
#print axioms Bolza.KYBall.KYNativeZMassTranslate.trialZ_readout
