/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalRadicand
import Bolza.PaperSkeleton.BolzaFN.C7Theta.EdgeZero
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalSegment

open Complex Set
open SphereMarking (lineHomeomorph)
open SlitLocalRadicand (offset offset_relation offset_pos offset_lt_one denominator localX)

private theorem coordinate_of_slit_real {q : ℂ} (hq : denominator q ≠ 0) {s : ℝ}
    (hs : 0 ≤ s) (hx : localX q = -(s : ℂ) * I) :
    q = (((s - offset) / (1 + offset * s) : ℝ) : ℂ) := by
  have hI : I * localX q = (q + (offset : ℂ)) / denominator q := by
    rw [localX, ← mul_assoc, mul_neg, I_mul_I, neg_neg, one_mul]
  have hs' : I * localX q = (s : ℂ) := by
    rw [hx, show I * (-(s : ℂ) * I) = -(s : ℂ) * (I * I) by ring, I_mul_I]
    ring
  have he : q + (offset : ℂ) = (s : ℂ) * denominator q :=
    (div_eq_iff hq).mp (hI.symm.trans hs')
  have hden : 0 < 1 + offset * s :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg offset_pos.le hs)
  rw [ofReal_div, ofReal_add, ofReal_mul, ofReal_one, ofReal_sub]
  have hn : (1 + (offset : ℂ) * (s : ℂ)) ≠ 0 := by exact_mod_cast hden.ne'
  apply (eq_div_iff hn).mpr
  unfold denominator at he
  linear_combination he

private theorem realCoordinate_mem {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    (s - offset) / (1 + offset * s) ∈ Icc (-offset) offset := by
  have hden : 0 < 1 + offset * s :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg offset_pos.le hs.1)
  constructor
  · apply (le_div_iff₀ hden).mpr
    nlinarith only [hs.1, mul_nonneg (sq_nonneg offset) hs.1]
  · apply (div_le_iff₀ hden).mpr
    have he : offset * (1 + offset * s) - (s - offset) = 2 * offset * (1 - s) := by
      linear_combination s * offset_relation
    apply sub_nonneg.mp
    rw [he]
    exact mul_nonneg (mul_nonneg (by norm_num) offset_pos.le) (sub_nonneg.mpr hs.2)

private theorem realCoordinate_image {r : ℝ} (hr : r ∈ Icc (-offset) offset) :
    ∃ s ∈ Icc (0 : ℝ) 1, -(s : ℂ) * I = localX (r : ℂ) := by
  let s := (r + offset) / (1 - offset * r)
  have hden : 0 < 1 - offset * r := by
    have hp := mul_le_mul_of_nonneg_left hr.2 offset_pos.le
    have hsq : offset ^ 2 < 1 := pow_lt_one₀ offset_pos.le offset_lt_one two_ne_zero
    nlinarith only [hp, hsq]
  refine ⟨s, ⟨div_nonneg (by linarith only [hr.1]) hden.le, ?_⟩, ?_⟩
  · dsimp only [s]
    apply (div_le_one₀ hden).mpr
    have h := mul_le_mul_of_nonneg_left hr.2 (by linarith only [offset_pos] : 0 ≤ 1 + offset)
    nlinarith only [h, offset_relation]
  · have hs : (s : ℂ) = ((r : ℂ) + (offset : ℂ)) / denominator (r : ℂ) := by
      simp only [s, denominator, ofReal_div, ofReal_add, ofReal_sub, ofReal_mul, ofReal_one]
    rw [hs, localX]
    ring

/-- In the symmetric cap coordinate the marked slit is the interval
joining the two real numbers `-offset` and `offset`. -/
theorem slit_iff_real_segment {q : ℂ} (hq : denominator q ≠ 0) :
    lineHomeomorph (localX q : OnePoint ℂ) ∈ Matching.edge 0 ↔
      ∃ r ∈ Icc (-offset) offset, q = (r : ℂ) := by
  rw [EdgeZero.edge_zero_eq]
  constructor
  · rintro ⟨s, hs, he⟩
    have hx : localX q = -(s : ℂ) * I :=
      OnePoint.coe_injective (lineHomeomorph.injective he.symm)
    exact ⟨(s - offset) / (1 + offset * s), realCoordinate_mem hs,
      coordinate_of_slit_real hq hs.1 hx⟩
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨s, hs, he⟩ := realCoordinate_image hr
    exact ⟨s, hs, congrArg (fun z : ℂ => lineHomeomorph (z : OnePoint ℂ)) he⟩

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitLocalSegment
