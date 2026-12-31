/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalRadicand
import Bolza.ThinPartChamberSheets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalRoot

open Complex Set Metric
open SlitLocalRadicand (offset offset_pos offset_lt_one denominator denominator_ne_zero
  localX radicand_factor)

private def scale : ℂ := (-I) * (1 - (offset : ℂ) ^ 4) / offset

private theorem scale_ne_zero : scale ≠ 0 := by
  have ha : offset ^ 4 < 1 := pow_lt_one₀ offset_pos.le offset_lt_one (by norm_num)
  have hterm : (1 - (offset : ℂ) ^ 4) ≠ 0 := by
    exact_mod_cast (sub_pos.mpr ha).ne'
  exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hterm)
    (ofReal_ne_zero.mpr offset_pos.ne')

private def first (q : ℂ) : ℂ := 1 + q ^ 2

private def second (q : ℂ) : ℂ := 1 - (offset : ℂ) ^ 2 * q ^ 2

private theorem sq_re_bound (q : ℂ) (hq : ‖q‖ < 1) : |(q ^ 2).re| < 1 := by
  refine (abs_re_le_norm (q ^ 2)).trans_lt ?_
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

private theorem first_slit (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) : first q ∈ slitPlane := by
  apply mem_slitPlane_iff.mpr
  refine Or.inl ?_
  have h := (abs_lt.mp (sq_re_bound q (mem_ball_zero_iff.mp hq))).1
  change 0 < (1 + q ^ 2 : ℂ).re
  rw [add_re, one_re]
  linarith only [h]

private theorem second_slit (q : ℂ) (hq : q ∈ ball (0 : ℂ) 1) : second q ∈ slitPlane := by
  have ha : ‖(offset : ℂ) * q‖ < 1 := by
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos offset_pos]
    exact (mul_le_mul_of_nonneg_right offset_lt_one.le (norm_nonneg q)).trans_lt
      (by simpa only [one_mul] using mem_ball_zero_iff.mp hq)
  have h := (abs_lt.mp (sq_re_bound _ ha)).2
  apply mem_slitPlane_iff.mpr
  refine Or.inl ?_
  change 0 < (1 - (offset : ℂ) ^ 2 * q ^ 2).re
  rw [← mul_pow, sub_re, one_re]
  linarith only [h]

private def root (q : ℂ) : ℂ := exp (log q / 2)

private theorem root_scale_sq : root scale ^ 2 = scale := by
  rw [root, pow_two, ← exp_add,
    show log scale / 2 + log scale / 2 = log scale by ring, exp_log scale_ne_zero]

/-- The two unit factors and the even denominator in the local radicand
give a continuous nonvanishing square factor on the chart disk. -/
def unitRoot (q : ℂ) : ℂ :=
  root scale * root (first q) * root (second q) / denominator q ^ 3

theorem unitRoot_continuous : ContinuousOn unitRoot (ball (0 : ℂ) 1) := by
  have hf : Continuous first := continuous_const.add (continuous_id.pow 2)
  have hs : Continuous second :=
    continuous_const.sub (continuous_const.mul (continuous_id.pow 2))
  have hd : Continuous denominator :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hrf : ContinuousOn (fun q => root (first q)) (ball (0 : ℂ) 1) :=
    continuous_exp.comp_continuousOn ((hf.continuousOn.clog first_slit).div_const 2)
  have hrs : ContinuousOn (fun q => root (second q)) (ball (0 : ℂ) 1) :=
    continuous_exp.comp_continuousOn ((hs.continuousOn.clog second_slit).div_const 2)
  exact ((continuous_const.continuousOn.mul hrf).mul hrs).div (hd.continuousOn.pow 3)
    (fun q hq => pow_ne_zero 3 (denominator_ne_zero hq))

theorem unitRoot_ne_zero {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1) : unitRoot q ≠ 0 :=
  div_ne_zero (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) (exp_ne_zero _))
    (pow_ne_zero 3 (denominator_ne_zero hq))

theorem radicand_eq_square_factor {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1) :
    localX q ^ 5 - localX q = (q ^ 2 - (offset : ℂ) ^ 2) * unitRoot q ^ 2 := by
  have hf : root (first q) ^ 2 = first q :=
    ThinPartChamberSheets.exp_half_square _ (first_slit q hq)
  have hs : root (second q) ^ 2 = second q :=
    ThinPartChamberSheets.exp_half_square _ (second_slit q hq)
  rw [radicand_factor q (denominator_ne_zero hq), unitRoot, div_pow,
    mul_pow, mul_pow, root_scale_sq, hf, hs, ← pow_mul] <;> rfl

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalRoot
