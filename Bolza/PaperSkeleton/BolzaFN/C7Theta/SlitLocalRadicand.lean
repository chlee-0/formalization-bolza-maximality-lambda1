/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalRadicand

open Complex Metric

/-- The two ends of the base slit have symmetric coordinates `± offset`
after a real Möbius change in the coordinate `I * z`. -/
def offset : ℝ := Real.sqrt 2 - 1

theorem offset_relation : offset ^ 2 + 2 * offset = 1 := by
  unfold offset
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

theorem offset_pos : 0 < offset := by
  unfold offset
  apply sub_pos.mpr
  apply (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg 2)).mp
  rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem offset_lt_one : offset < 1 := by
  have h : Real.sqrt 2 < 2 := by
    apply (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num : (0 : ℝ) ≤ 2)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold offset
  linarith only [h]

def denominator (q : ℂ) : ℂ := 1 - (offset : ℂ) * q

private def numerator (q : ℂ) : ℂ := q + (offset : ℂ)

def localX (q : ℂ) : ℂ := (-I) * ((q + (offset : ℂ)) / denominator q)

theorem denominator_ne_zero {q : ℂ} (hq : q ∈ ball (0 : ℂ) 1) : denominator q ≠ 0 := by
  intro h
  have he : (offset : ℂ) * q = 1 := (sub_eq_zero.mp h).symm
  have hn : ‖(offset : ℂ) * q‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos offset_pos]
    calc
      offset * ‖q‖ ≤ 1 * ‖q‖ := mul_le_mul_of_nonneg_right offset_lt_one.le (norm_nonneg _)
      _ < 1 := by simpa only [one_mul] using mem_ball_zero_iff.mp hq
  rw [he, norm_one] at hn
  exact (lt_irrefl 1) hn

private theorem offset_relation_complex :
    (offset : ℂ) ^ 2 + 2 * (offset : ℂ) = 1 := by
  exact_mod_cast offset_relation

private theorem numerator_sub (q : ℂ) :
    numerator q - denominator q = (1 + (offset : ℂ)) * (q - offset) := by
  unfold numerator denominator
  linear_combination offset_relation_complex

private theorem numerator_add (q : ℂ) :
    (offset : ℂ) * (numerator q + denominator q) =
      (1 - (offset : ℂ)) * ((offset : ℂ) * q + 1) := by
  unfold numerator denominator
  linear_combination offset_relation_complex

private theorem numerator_squares (q : ℂ) :
    numerator q ^ 2 + denominator q ^ 2 = (1 + (offset : ℂ) ^ 2) * (1 + q ^ 2) := by
  unfold numerator denominator
  ring

private theorem numerator_product (q : ℂ) :
    (offset : ℂ) * (numerator q * denominator q * (numerator q ^ 4 - denominator q ^ 4)) =
      (1 - (offset : ℂ) ^ 4) * (q ^ 2 - (offset : ℂ) ^ 2) *
        (1 + q ^ 2) * (1 - (offset : ℂ) ^ 2 * q ^ 2) := by
  calc
    _ = numerator q * denominator q * (numerator q - denominator q) *
          ((offset : ℂ) * (numerator q + denominator q)) *
          (numerator q ^ 2 + denominator q ^ 2) := by ring
    _ = _ := by
      rw [numerator_sub, numerator_add, numerator_squares]
      unfold numerator denominator
      ring

private theorem cleared_radicand (q : ℂ) (hd : denominator q ≠ 0) :
    denominator q ^ 6 * (localX q ^ 5 - localX q) =
      (-I) * (numerator q * denominator q * (numerator q ^ 4 - denominator q ^ 4)) := by
  have hI : (-I : ℂ) ^ 5 = -I := by
    rw [show (5 : ℕ) = 2 * 2 + 1 from rfl, pow_succ, pow_mul, neg_sq, I_sq]
    norm_num
  change denominator q ^ 6 *
    (((-I) * (numerator q / denominator q)) ^ 5 - (-I) * (numerator q / denominator q)) = _
  rw [mul_pow, hI, div_pow]
  field_simp [hd] <;> ring

/-- The two local branch points supply the quadratic factor. The other
four branches give two unit factors and a nonzero constant, with an
even power of the Möbius denominator. -/
theorem radicand_factor (q : ℂ) (hd : denominator q ≠ 0) :
    localX q ^ 5 - localX q =
      (q ^ 2 - (offset : ℂ) ^ 2) *
        (((-I) * (1 - (offset : ℂ) ^ 4) / offset) *
          (1 + q ^ 2) * (1 - (offset : ℂ) ^ 2 * q ^ 2) / denominator q ^ 6) := by
  have ha : (offset : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr offset_pos.ne'
  apply mul_left_cancel₀ (mul_ne_zero ha (pow_ne_zero 6 hd))
  calc
    _ = (-I) * ((offset : ℂ) *
        (numerator q * denominator q * (numerator q ^ 4 - denominator q ^ 4))) := by
      rw [mul_assoc, cleared_radicand q hd]
      ring
    _ = (-I) * ((1 - (offset : ℂ) ^ 4) * (q ^ 2 - (offset : ℂ) ^ 2) *
        (1 + q ^ 2) * (1 - (offset : ℂ) ^ 2 * q ^ 2)) :=
      congrArg (fun x : ℂ => (-I) * x) (numerator_product q)
    _ = _ := by field_simp [ha, hd] <;> ring

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalRadicand
