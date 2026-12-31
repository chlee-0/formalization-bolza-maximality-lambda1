/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChordLine

open Set

/-- The signed imaginary coordinate after moving the chord to the interval [0, 1]. -/
def chordSide (p q z : ℂ) : ℝ := ((z - p) / (q - p)).im

theorem chordSide_continuous (p q : ℂ) : Continuous (chordSide p q) :=
  Complex.continuous_im.comp ((continuous_id.sub continuous_const).div_const (q - p))

private theorem chordSide_left (p q : ℂ) : chordSide p q p = 0 := by
  simp [chordSide]

private theorem chordSide_right {p q : ℂ} (hne : p ≠ q) : chordSide p q q = 0 := by
  rw [chordSide, div_self (sub_ne_zero.mpr hne.symm), Complex.one_im]

private theorem normSq_line (p q : ℂ) (t : ℝ) :
    Complex.normSq (p + (t : ℂ) * (q - p)) =
      (1 - t) * Complex.normSq p + t * Complex.normSq q -
        t * (1 - t) * Complex.normSq (q - p) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re, Complex.sub_im]
  ring

/-- A secant line meets the complex unit circle exactly at the two defining points. -/
theorem chordSide_zero_iff {p q z : ℂ} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hz : ‖z‖ = 1)
    (hne : p ≠ q) : chordSide p q z = 0 ↔ z = p ∨ z = q := by
  constructor
  · intro h
    let t : ℝ := ((z - p) / (q - p)).re
    have he : (z - p) / (q - p) = (t : ℂ) := by
      apply Complex.ext
      · exact (Complex.ofReal_re t).symm
      · simpa only [chordSide, Complex.ofReal_im] using h
    have hd : q - p ≠ 0 := sub_ne_zero.mpr hne.symm
    have hmul := (div_eq_iff hd).mp he
    have hparam : z = p + (t : ℂ) * (q - p) := by rw [← hmul]; ring
    have hp' : Complex.normSq p = 1 := by rw [← Complex.sq_norm, hp]; norm_num
    have hq' : Complex.normSq q = 1 := by rw [← Complex.sq_norm, hq]; norm_num
    have hz' : Complex.normSq z = 1 := by rw [← Complex.sq_norm, hz]; norm_num
    rw [hparam, normSq_line, hp', hq'] at hz'
    have hprod : t * (1 - t) * Complex.normSq (q - p) = 0 := by nlinarith only [hz']
    have ht : t * (1 - t) = 0 := (mul_eq_zero.mp hprod).resolve_right
      (Complex.normSq_pos.mpr hd).ne'
    rcases mul_eq_zero.mp ht with hzero | hone
    · left
      simpa only [hzero, Complex.ofReal_zero, zero_mul, add_zero] using hparam
    · right
      have ht' : t = 1 := by linarith only [hone]
      rw [ht', Complex.ofReal_one, one_mul] at hparam
      exact hparam.trans (by ring)
  · rintro (he | he)
    · rw [he]
      exact chordSide_left p q
    · rw [he]
      exact chordSide_right hne

private theorem chordSide_affine (p q r s : ℂ) (u v : ℝ) (huv : u + v = 1) :
    chordSide p q (u • r + v • s) = u * chordSide p q r + v * chordSide p q s := by
  have hc : (u : ℂ) + (v : ℂ) = 1 := by
    rw [← Complex.ofReal_add, huv, Complex.ofReal_one]
  have he : u • r + v • s - p = (u : ℂ) * (r - p) + (v : ℂ) * (s - p) := by
    simp only [Complex.real_smul]
    calc
      (u : ℂ) * r + (v : ℂ) * s - p =
          (u : ℂ) * r + (v : ℂ) * s - ((u : ℂ) + (v : ℂ)) * p := by rw [hc, one_mul]
      _ = _ := by ring
  simp only [chordSide, he, add_div, mul_div_assoc, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

private theorem positive_combination {u v x y : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (hx : 0 < x) (hy : 0 < y) : 0 < u * x + v * y := by
  by_cases h : 0 < u
  · exact add_pos_of_pos_of_nonneg (mul_pos h hx) (mul_nonneg hv hy.le)
  · have h' : 0 < v := by linarith
    exact add_pos_of_nonneg_of_pos (mul_nonneg hu hx.le) (mul_pos h' hy)

theorem disjoint_chords_of_same_side {p q r s : ℂ} (hpq : p ≠ q)
    (hr : chordSide p q r ≠ 0) (hs : chordSide p q s ≠ 0)
    (hside : 0 ≤ chordSide p q r ↔ 0 ≤ chordSide p q s) :
    Disjoint (segment ℝ p q) (segment ℝ r s) := by
  apply Set.disjoint_left.mpr
  intro z hz hw
  have hzero : chordSide p q z = 0 := by
    obtain ⟨u, v, _, _, huv, rfl⟩ := hz
    rw [chordSide_affine p q p q u v huv, chordSide_left p q, chordSide_right hpq]
    simp
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := hw
  rw [chordSide_affine p q r s u v huv] at hzero
  by_cases h : 0 ≤ chordSide p q r
  · exact (positive_combination hu hv huv (lt_of_le_of_ne h (Ne.symm hr))
      (lt_of_le_of_ne (hside.mp h) (Ne.symm hs))).ne' hzero
  · have hr' : 0 < -chordSide p q r := neg_pos.mpr (lt_of_not_ge h)
    have hs' : 0 < -chordSide p q s := neg_pos.mpr (lt_of_not_ge (fun hs' => h (hside.mpr hs')))
    have H := positive_combination hu hv huv hr' hs'
    rw [mul_neg, mul_neg, ← neg_add, hzero, neg_zero] at H
    exact (lt_irrefl 0) H

end Bolza.CutMeshPlanarNormalChordLine
