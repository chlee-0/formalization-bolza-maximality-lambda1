/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoCapKernel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The elliptic kernel estimate, using only `1 ≤ cosh x`. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoCapKernelBound

open RhoCapKernel

private theorem weighted_pair (u : ℝ) (hu : 1 ≤ u) :
    (1 / 4) * (u / (u - Real.sqrt 2 / 2) + u / (u + Real.sqrt 2 / 2)) =
      u ^ 2 / (2 * u ^ 2 - 1) := by
  let s := Real.sqrt 2 / 2
  have hs : s ^ 2 = 1 / 2 := by
    dsimp [s]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hm : 0 < u - s := sub_pos.mpr (sqrt_two_half_lt_one.trans_le hu)
  have hp : 0 < u + s := by dsimp [s]; linarith [Real.sqrt_nonneg 2]
  have hd : 0 < 2 * u ^ 2 - 1 := by nlinarith [sq_nonneg (u - 1)]
  change (1 / 4) * (u / (u - s) + u / (u + s)) = u ^ 2 / (2 * u ^ 2 - 1)
  have hprod : (u - s) * (u + s) = (2 * u ^ 2 - 1) / 2 := by
    nlinarith only [hs]
  have hadd : u / (u - s) + u / (u + s) = (2 * u ^ 2) / ((u - s) * (u + s)) := by
    field_simp [hm.ne', hp.ne'] <;> ring
  rw [hadd, hprod]
  field_simp [hd.ne'] <;> ring

private theorem coefficient_le (u : ℝ) (hu : 1 ≤ u) :
    u ^ 2 / (2 * u ^ 2 - 1) - 1 / 4 - u / (8 * (u + 1)) ≤ 11 / 16 := by
  have h₁ : u ^ 2 / (2 * u ^ 2 - 1) ≤ 1 := by
    rw [div_le_iff₀ (by nlinarith [sq_nonneg (u - 1)] : 0 < 2 * u ^ 2 - 1)]
    nlinarith [sq_nonneg (u - 1)]
  have h₂ : (1 / 16 : ℝ) ≤ u / (8 * (u + 1)) := by
    rw [le_div_iff₀ (by linarith : 0 < 8 * (u + 1))]
    linarith
  linarith

theorem rhoKernel_le (x : ℝ) : rhoKernel x ≤ (11 / 16) * kα 0 x := by
  let u := Real.cosh x
  let s := Real.sqrt 2 / 2
  have hu : 1 ≤ u := Real.one_le_cosh x
  have hu₀ : u ≠ 0 := by linarith
  have hk : 0 ≤ kα 0 x := by
    unfold RhoCapKernel.kα SigmaCapNumericsKernel.kα
    exact div_nonneg (Real.cosh_pos _).le (by linarith)
  have hrepr (a : ℝ) :
      kα a x = kα 0 x * (u / (u - a)) := by
    change Real.cosh (x / 2) / (u - a) = Real.cosh (x / 2) / (u - 0) * (u / (u - a))
    rw [sub_zero, ← mul_div_assoc, div_mul_cancel₀ _ hu₀]
  have heq : rhoKernel x = kα 0 x *
      (u ^ 2 / (2 * u ^ 2 - 1) - 1 / 4 - u / (8 * (u + 1))) := by
    unfold rhoKernel
    change (1 / 4) * (kα s x + kα (-s) x - kα 0 x) - (1 / 8) * kα (-1) x = _
    rw [hrepr s, hrepr (-s), hrepr (-1), sub_neg_eq_add, sub_neg_eq_add,
      ← weighted_pair u hu]
    have hlast : u / (8 * (u + 1)) = (1 / 8) * (u / (u + 1)) := by
      field_simp [show u + 1 ≠ 0 by linarith] <;> ring
    rw [hlast]
    ring
  rw [heq, mul_comm (11 / 16 : ℝ)]
  exact mul_le_mul_of_nonneg_left (coefficient_le u hu) hk

theorem k_zero_le_one (x : ℝ) : kα 0 x ≤ 1 := by
  unfold RhoCapKernel.kα SigmaCapNumericsKernel.kα
  rw [sub_zero, div_le_one (Real.cosh_pos x)]
  apply Real.cosh_le_cosh.mpr
  rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
  linarith [abs_nonneg x]

end Bolza.SpectralTrace.RhoCapKernelBound
