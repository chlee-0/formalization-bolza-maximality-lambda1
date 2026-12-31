/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ShortDisplacementScalars

def s : ℝ := Real.sqrt 2
def c : ℝ := Real.sqrt (2 + s)
def d : ℝ := Real.sqrt (2 - s)

theorem s_sq : s ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem s_lo : (7 / 5 : ℝ) < s := by
  apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg 2)).mp
  change (7 / 5 : ℝ) ^ 2 < s ^ 2
  rw [s_sq]
  norm_num

theorem s_hi : s < (17 / 12 : ℝ) := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg 2) (by norm_num)).mp
  change s ^ 2 < (17 / 12 : ℝ) ^ 2
  rw [s_sq]
  norm_num

theorem c_sq : c ^ 2 = 2 + s := Real.sq_sqrt (by linarith [s_lo])

theorem d_sq : d ^ 2 = 2 - s := Real.sq_sqrt (by linarith [s_hi])

private theorem c_lo : (11 / 6 : ℝ) < c := by
  apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  change (11 / 6 : ℝ) ^ 2 < c ^ 2
  rw [c_sq]
  linarith [s_lo]

private theorem c_hi : c < 2 := by
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
  change c ^ 2 < (2 : ℝ) ^ 2
  rw [c_sq]
  linarith [s_hi]

private theorem d_lo : (3 / 4 : ℝ) < d := by
  apply (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
  change (3 / 4 : ℝ) ^ 2 < d ^ 2
  rw [d_sq]
  linarith [s_hi]

private theorem even_positive (a b : ℤ)
    (h : 2 < (a : ℝ) + b * s) (hcap : (a : ℝ) + b * s < 1 + s)
    (hconj : |(a : ℝ) - b * s| ≤ 2) : False := by
  have hs : 0 < s := by linarith [s_lo]
  obtain ⟨hl, hu⟩ := abs_le.mp hconj
  have hlo : (0 : ℝ) < b := by
    by_contra! hb
    linarith [mul_nonpos_of_nonpos_of_nonneg hb hs.le]
  have hhi : (b : ℝ) < 2 := by
    by_contra! hb
    linarith [mul_le_mul_of_nonneg_right hb hs.le, s_lo]
  have hlo' : 0 < b := by exact_mod_cast hlo
  have hhi' : b < 2 := by exact_mod_cast hhi
  have hb : b = 1 := by omega
  subst b
  norm_num at h hcap
  have ha : (0 : ℝ) < a := by linarith [s_hi]
  have ha' : 0 < a := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  linarith

theorem even_gap (a b : ℤ)
    (hconj : |(a : ℝ) - b * s| ≤ 2)
    (hcap : |(a : ℝ) + b * s| < 1 + s) :
    |(a : ℝ) + b * s| ≤ 2 := by
  by_contra! h
  rcases le_total 0 ((a : ℝ) + b * s) with hh | hh
  · rw [abs_of_nonneg hh] at h hcap
    exact even_positive a b h hcap hconj
  · rw [abs_of_nonpos hh] at h hcap
    apply even_positive (-a) (-b)
    · push_cast; linarith
    · push_cast; linarith
    · push_cast
      rw [show -(a : ℝ) - - (b : ℝ) * s = -((a : ℝ) - b * s) by ring, abs_neg]
      exact hconj

private theorem odd_box (a b : ℤ)
    (hlo : 1 < (a : ℝ) + b * s) (hhi : (a : ℝ) + b * s < 4 / 3)
    (hconj : |(a : ℝ) - b * s| < 8 / 3) : False := by
  have hs : 0 < s := by linarith [s_lo]
  obtain ⟨hl, hu⟩ := abs_lt.mp hconj
  have hb0 : (-1 : ℝ) < b := by
    by_contra! hb
    linarith [mul_le_mul_of_nonneg_right hb hs.le, s_lo]
  have hb2 : (b : ℝ) < 2 := by
    by_contra! hb
    linarith [mul_le_mul_of_nonneg_right hb hs.le, s_lo]
  have hb0' : -1 < b := by exact_mod_cast hb0
  have hb2' : b < 2 := by exact_mod_cast hb2
  have hb : b = 0 ∨ b = 1 := by omega
  rcases hb with rfl | rfl
  · norm_num at hlo hhi
    have h1 : 1 < a := by exact_mod_cast hlo
    have h2 : (a : ℝ) < 2 := by linarith
    have h2' : a < 2 := by exact_mod_cast h2
    omega
  · norm_num at hlo hhi
    have h0 : (-1 : ℝ) < a := by linarith [s_hi]
    have h1 : (a : ℝ) < 0 := by linarith [s_lo]
    have h0' : -1 < a := by exact_mod_cast h0
    have h1' : a < 0 := by exact_mod_cast h1
    omega

private theorem odd_positive (a b : ℤ)
    (h : 2 < c * ((a : ℝ) + b * s)) (hcap : c * ((a : ℝ) + b * s) < 1 + s)
    (hconj : |d * ((a : ℝ) - b * s)| ≤ 2) : False := by
  have hc : 0 < c := by linarith [c_lo]
  have hd : 0 < d := by linarith [d_lo]
  apply odd_box a b
  · by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle hc.le, c_hi]
  · by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle hc.le, c_lo, s_hi]
  · rw [abs_mul, abs_of_pos hd] at hconj
    by_contra! hle
    linarith [mul_le_mul_of_nonneg_left hle hd.le, d_lo]

theorem odd_gap (a b : ℤ)
    (hconj : |d * ((a : ℝ) - b * s)| ≤ 2)
    (hcap : |c * ((a : ℝ) + b * s)| < 1 + s) :
    |c * ((a : ℝ) + b * s)| ≤ 2 := by
  by_contra! h
  rcases le_total 0 (c * ((a : ℝ) + b * s)) with hh | hh
  · rw [abs_of_nonneg hh] at h hcap
    exact odd_positive a b h hcap hconj
  · rw [abs_of_nonpos hh] at h hcap
    apply odd_positive (-a) (-b)
    · push_cast
      rwa [show c * (-(a : ℝ) + -(b : ℝ) * s) = -(c * ((a : ℝ) + b * s)) by ring]
    · push_cast
      rwa [show c * (-(a : ℝ) + -(b : ℝ) * s) = -(c * ((a : ℝ) + b * s)) by ring]
    · push_cast
      rw [show d * (-(a : ℝ) - -(b : ℝ) * s) = -(d * ((a : ℝ) - b * s)) by ring,
        abs_neg]
      exact hconj

end Bolza.SpectralTrace.ShortDisplacementScalars
