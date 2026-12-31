/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2AOctagonGenerators.MatrixBase
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A rational bound for the intersection of the eight supporting half-spaces. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.CompactArithmetic

open Bolza.R2AOctagonGenerators.MatrixBase (a b u)

theorem sqrt_two_le : Real.sqrt 2 ≤ 17 / 12 := by
  have hs := Bolza.BolzaQuaternionOrder.sqrt2_mul
  by_contra! h
  nlinarith only [hs, mul_pos (sub_pos.mpr h)
    (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg 2) (by norm_num : 0 < (17 / 12 : ℝ)))]

theorem side_height_le : u ^ 2 ≤ 23 := by
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hb : b ≤ 9 / 4 := by
    by_contra! h
    have hp := mul_pos (sub_pos.mpr h) (add_pos_of_nonneg_of_pos hb0 (by norm_num :
      0 < (9 / 4 : ℝ)))
    nlinarith only [hp, Bolza.BolzaQuaternionOrder.sB_mul, sqrt_two_le]
  have hu0 : 0 ≤ u := by
    unfold u a
    linarith only [hb0, Real.sqrt_nonneg 2]
  have hu : u ≤ 19 / 4 := by
    unfold u a
    linarith only [sqrt_two_le, hb]
  have hs := (sq_le_sq₀ hu0 (by norm_num : 0 ≤ (19 / 4 : ℝ))).mpr hu
  linarith only [hs]

private theorem corner_bound_of_order {x y A B : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hA : x ≤ A) (hB : x + y ≤ B) :
    x ^ 2 + y ^ 2 ≤ A ^ 2 + (B - A) ^ 2 := by
  by_cases hs : x ≤ B / 2
  · have hhalf : 0 ≤ B / 2 := hx.trans hs
    have hx2 := (sq_le_sq₀ hx hhalf).mpr hs
    have hy2 := (sq_le_sq₀ hy hhalf).mpr (hyx.trans hs)
    nlinarith only [hx2, hy2, sq_nonneg (A - B / 2)]
  · have hby : y ≤ B - x := by linarith only [hB]
    have hy2 := (sq_le_sq₀ hy (hy.trans hby)).mpr hby
    have hprod := mul_nonneg (sub_nonneg.mpr hA) (show 0 ≤ A + x - B by linarith)
    nlinarith only [hy2, hprod]

private theorem abs_sum_le {x y B : ℝ} (hadd : |x + y| ≤ B) (hsub : |x - y| ≤ B) :
    |x| + |y| ≤ B := by
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · rw [abs_of_nonneg hx, abs_of_nonneg hy]
    exact (le_abs_self _).trans hadd
  · rw [abs_of_nonneg hx, abs_of_nonpos (le_of_not_ge hy), ← sub_eq_add_neg]
    exact (le_abs_self _).trans hsub
  · rw [abs_of_nonpos (le_of_not_ge hx), abs_of_nonneg hy]
    linarith only [(neg_le_abs (x - y)).trans hsub]
  · rw [abs_of_nonpos (le_of_not_ge hx), abs_of_nonpos (le_of_not_ge hy), ← neg_add]
    exact (neg_le_abs _).trans hadd

/-- The eight signed linear bounds keep the Klein radius squared at most `99 / 100`. -/
theorem klein_radius_bound {x y T : ℝ}
    (hx : |x| ≤ 11 / 12 * T) (hy : |y| ≤ 11 / 12 * T)
    (hadd : |x + y| ≤ 187 / 144 * T) (hsub : |x - y| ≤ 187 / 144 * T) :
    x ^ 2 + y ^ 2 ≤ 99 / 100 * T ^ 2 := by
  have hB := abs_sum_le hadd hsub
  have hs : |x| ^ 2 + |y| ^ 2 ≤ (11 / 12 * T) ^ 2 + (187 / 144 * T - 11 / 12 * T) ^ 2 := by
    rcases le_total |y| |x| with h | h
    · exact corner_bound_of_order (abs_nonneg x) (abs_nonneg y) h hx hB
    · rw [add_comm]
      exact corner_bound_of_order (abs_nonneg y) (abs_nonneg x) h hy (by simpa only [add_comm] using hB)
  rw [sq_abs, sq_abs] at hs
  nlinarith only [hs, sq_nonneg T]

end Bolza.R2EOctagonBelyiSide.CompactArithmetic
