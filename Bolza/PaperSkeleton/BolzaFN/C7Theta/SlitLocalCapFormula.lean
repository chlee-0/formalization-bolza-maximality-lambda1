/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalRadicand
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitSphericalCaps
import Bolza.SphereGeneratorAction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCapFormula

open Complex Set Metric
open SphereMarking (Ambient lineHomeomorph)
open SlitLocalRadicand (offset offset_relation offset_pos denominator localX)
open SlitSphericalCaps (height cap)

theorem height_line (z : ℂ) :
    height 0 (lineHomeomorph (z : OnePoint ℂ)) = BranchTrial.sphereZ z - BranchTrial.sphereY z :=
  congrArg (fun p : Ambient => p 2 - p 1) (SphereMarking.line_formula z)

private def numerator (q : ℂ) : ℂ := (-I) * (q + (offset : ℂ))

private theorem numerator_re (q : ℂ) : (numerator q).re = q.im := by
  simp [numerator, mul_re, add_im, neg_re, neg_im]

private theorem numerator_im (q : ℂ) : (numerator q).im = -(q.re + offset) := by
  simp [numerator, mul_im, add_re, neg_re, neg_im]

private theorem denominator_re (q : ℂ) : (denominator q).re = 1 - offset * q.re := by
  simp [denominator, sub_re, mul_re]

private theorem denominator_im (q : ℂ) : (denominator q).im = -(offset * q.im) := by
  simp [denominator, sub_im, mul_im]

private theorem norm_sum (q : ℂ) :
    normSq (denominator q) + normSq (numerator q) = (1 + offset ^ 2) * (1 + normSq q) := by
  simp only [normSq_apply, numerator_re, numerator_im, denominator_re, denominator_im]
  ring

private theorem height_numerator (q : ℂ) :
    normSq (denominator q) - normSq (numerator q) -
        2 * ((numerator q).im * (denominator q).re - (numerator q).re * (denominator q).im) =
      (1 + offset) * (1 - normSq q) * (1 + offset ^ 2) := by
  have hscale : (1 + offset) * (1 + offset ^ 2) = 4 * offset := by
    linear_combination (offset - 1) * offset_relation
  calc
    _ = 4 * offset * (1 - normSq q) := by
      simp only [normSq_apply, numerator_re, numerator_im, denominator_re, denominator_im]
      linear_combination (q.re * q.re + q.im * q.im - 1 - 2 * q.re) * offset_relation
    _ = _ := by rw [mul_right_comm (1 + offset), hscale]

/-- The height at the first slit depends only on the modulus of its
symmetric Möbius coordinate. -/
theorem local_height (q : ℂ) (hq : denominator q ≠ 0) :
    height 0 (lineHomeomorph (localX q : OnePoint ℂ)) =
      (1 + offset) * (1 - normSq q) / (1 + normSq q) := by
  have he : localX q = numerator q / denominator q := by
    simp only [localX, numerator, mul_div_assoc]
  rw [he, height_line]
  obtain ⟨_, hy, hz⟩ := SphereGeneratorAction.sphere_ratio (numerator q) (denominator q) hq
  rw [hy, hz, ← sub_div, height_numerator, norm_sum]
  have hd : (1 + offset ^ 2 : ℝ) ≠ 0 := by positivity
  have hq' : (1 + normSq q : ℝ) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (BranchTrial.normSq_nonneg q))
  field_simp [hd, hq'] <;> ring

def radiusSq (d : ℝ) : ℝ := (1 + offset - d) / (1 + offset + d)

theorem local_mem_cap (q : ℂ) (hq : denominator q ≠ 0) {d : ℝ} (hd : 0 ≤ d) :
    lineHomeomorph (localX q : OnePoint ℂ) ∈ cap d 0 ↔ normSq q ≤ radiusSq d := by
  have hq' : 0 < 1 + normSq q :=
    add_pos_of_pos_of_nonneg zero_lt_one (BranchTrial.normSq_nonneg q)
  have hd' : 0 < 1 + offset + d := by linarith only [offset_pos, hd]
  change d ≤ height 0 (lineHomeomorph (localX q : OnePoint ℂ)) ↔ _
  rw [local_height q hq, radiusSq, le_div_iff₀ hq', le_div_iff₀ hd']
  constructor <;> intro h <;> nlinarith only [h]

theorem radiusSq_bounds {d : ℝ} (hd : 0 < d) (hd' : d < 1) :
    offset ^ 2 < radiusSq d ∧ radiusSq d < 1 := by
  have hden : 0 < 1 + offset + d := by linarith only [offset_pos, hd]
  have hunit : (1 + offset + 1) * offset ^ 2 = offset := by
    linear_combination offset * offset_relation
  unfold radiusSq
  constructor
  · apply (lt_div_iff₀ hden).mpr
    calc
      offset ^ 2 * (1 + offset + d) ≤ offset ^ 2 * (1 + offset + 1) :=
        mul_le_mul_of_nonneg_left (by linarith only [hd']) (sq_nonneg offset)
      _ = offset := (mul_comm _ _).trans hunit
      _ < 1 + offset - d := by linarith only [hd']
  · apply (div_lt_iff₀ hden).mpr
    linarith only [hd]

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalCapFormula
