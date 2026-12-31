/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChordAffine
public import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSecantDisk

open Set Metric
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalChordAffine

theorem normSq_secant (p q : ℂ) (t : ℝ) :
    Complex.normSq (p + (t : ℂ) * (q - p)) =
      (1 - t) * Complex.normSq p + t * Complex.normSq q -
        t * (1 - t) * Complex.normSq (q - p) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem segment_of_zero {p q z : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q)
    (hz : z ∈ closedBall (0 : ℂ) 1) (hzero : chordSide p q z = 0) : z ∈ segment ℝ p q := by
  let t : ℝ := ((z - p) / (q - p)).re
  have he : (z - p) / (q - p) = (t : ℂ) := by
    apply Complex.ext
    · exact (Complex.ofReal_re t).symm
    · simpa only [chordSide, Complex.ofReal_im] using hzero
  have hd : q - p ≠ 0 := sub_ne_zero.mpr hpq.symm
  have hmul := (div_eq_iff hd).mp he
  have hparam : z = p + (t : ℂ) * (q - p) := by rw [← hmul]; ring
  have hp' : Complex.normSq p = 1 := by rw [← Complex.sq_norm, hp]; norm_num
  have hq' : Complex.normSq q = 1 := by rw [← Complex.sq_norm, hq]; norm_num
  have hz' : Complex.normSq z ≤ 1 := by
    have hzNorm := mem_closedBall_zero_iff.mp hz
    rw [← Complex.sq_norm, pow_two]
    exact (mul_le_mul hzNorm hzNorm (norm_nonneg z) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (by norm_num)
  rw [hparam, normSq_secant, hp', hq'] at hz'
  have hprod : 0 ≤ t * (1 - t) * Complex.normSq (q - p) := by nlinarith only [hz']
  have hpos := Complex.normSq_pos.mpr hd
  have ht0 : 0 ≤ t := by
    by_contra! hn
    exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hn (by linarith)) hpos)
  have ht1 : t ≤ 1 := by
    by_contra! hn
    exact (not_lt_of_ge hprod) (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith) (by linarith)) hpos)
  refine ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, by ring, ?_⟩
  rw [hparam]
  simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
  ring

/-- In the closed round disk the zero set of the secant coordinate is the
closed chord, including its two rim endpoints. -/
theorem secant_zeroSet_eq_chord {p q : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : p ≠ q) :
    closedBall (0 : ℂ) 1 ∩ {z | chordSide p q z = 0} = segment ℝ p q := by
  apply Subset.antisymm
  · exact fun z hz => segment_of_zero hp hq hpq hz.1 hz.2
  · intro z hz
    have hdisk := (convex_closedBall (0 : ℂ) 1).segment_subset
      (mem_closedBall_zero_iff.mpr hp.le) (mem_closedBall_zero_iff.mpr hq.le) hz
    refine ⟨hdisk, ?_⟩
    obtain ⟨a, b, _, _, hab, rfl⟩ := hz
    change chordSide p q (a • p + b • q) = 0
    have hleft : chordSide p q p = 0 := by simp [chordSide]
    have hright : chordSide p q q = 0 := by
      rw [chordSide, div_self (sub_ne_zero.mpr hpq.symm), Complex.one_im]
    rw [chordSide_affine_combination p q p q a b hab, hleft, hright]
    simp

end Bolza.CutMeshPlanarNormalSecantDisk
