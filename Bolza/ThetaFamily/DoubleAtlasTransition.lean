/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSurfaceLift
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.DoubleAtlasTransition

open scoped UpperHalfPlane MatrixGroups
open ThinPartUniformizingAction
open ThinPartSurfaceLift (fixed_equations)

private theorem fixed_point_coefficients (a : SL(2, ℝ)) (z : ℍ) (hz : nativeSL2 a z = z) :
    a 0 0 = 2 * a 1 0 * z.re + a 1 1 ∧ a 0 1 = -(a 1 0) * (z.re^2 + z.im^2) := by
  obtain ⟨hr, hi⟩ := fixed_equations a z hz
  have h : a 0 0 = 2 * a 1 0 * z.re + a 1 1 := by
    apply mul_right_cancel₀ z.im_ne_zero
    linear_combination hi
  exact ⟨h, by rw [h] at hr; linear_combination hr⟩

private theorem positive_fix_two (a : SL(2, ℝ)) {z w : ℍ} (hne : z ≠ w)
    (hz : nativeSL2 a z = z) (hw : nativeSL2 a w = w) : nativeSL2 a = 1 := by
  obtain ⟨hz₁, hz₂⟩ := fixed_point_coefficients a z hz
  obtain ⟨hw₁, hw₂⟩ := fixed_point_coefficients a w hw
  have hc : a 1 0 = 0 := by
    by_contra hc
    have hr : z.re = w.re := by
      apply mul_left_cancel₀ hc
      linarith only [hz₁, hw₁]
    have hi : z.im ^ 2 = w.im ^ 2 := by
      apply mul_left_cancel₀ hc
      rw [hr] at hz₂
      linarith only [hz₂, hw₂]
    exact hne (UpperHalfPlane.ext (Complex.ext hr
      ((sq_eq_sq₀ z.im_pos.le w.im_pos.le).mp hi)))
  have hb : a 0 1 = 0 := by rw [hc, neg_zero, zero_mul] at hz₂; exact hz₂
  have hd : a 0 0 = a 1 1 := by simpa only [hc, mul_zero, zero_mul, zero_add] using hz₁
  have hdet := ThinPartHyperbolicNormalForm.determinant a
  have hs : (a 0 0)^2 = (1 : ℝ)^2 := by
    rw [hb, hc, ← hd] at hdet
    nlinarith only [hdet]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with h | h
  · have he : a = 1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, ← hd, h]
    rw [he, nativeSL2.map_one]
  · have he : a = -1 := by
      apply Subtype.ext
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hb, hc, ← hd, h]
    rw [he, nativeSL2_neg_one]

/-- Positive extensions that agree at two distinct points of a seam or
cuff agree as plane motions. The matrix representative can have either sign. -/
theorem positive_agree_two (a b : SL(2, ℝ)) {z w : ℍ} (hne : z ≠ w)
    (hz : nativeSL2 a z = nativeSL2 b z) (hw : nativeSL2 a w = nativeSL2 b w) :
    nativeSL2 a = nativeSL2 b := by
  have hfix (p : ℍ) (hp : nativeSL2 a p = nativeSL2 b p) :
      nativeSL2 (a⁻¹ * b) p = p := by
    rw [nativeSL2.map_mul, IsometryEquiv.mul_apply, ← hp, nativeSL2.map_inv]
    exact (nativeSL2 a).symm_apply_apply p
  have he := positive_fix_two (a⁻¹ * b) hne (hfix z hz) (hfix w hw)
  rw [nativeSL2.map_mul, nativeSL2.map_inv] at he
  exact inv_mul_eq_one.mp he

end Bolza.ThetaFamily.DoubleAtlasTransition
