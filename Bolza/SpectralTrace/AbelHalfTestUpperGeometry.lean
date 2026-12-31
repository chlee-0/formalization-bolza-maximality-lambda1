/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelInversionTest
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Compare the point-pair argument at the normalized centre with the
Euclidean radius and hyperbolic area density. -/

noncomputable section

open scoped UpperHalfPlane

namespace Bolza.SpectralTrace.AbelHalfTestUpperGeometry

open AbelInversionTest (pointPairArg pointPairArg_nonneg)

/-- The numerator of the point-pair argument at height one. -/
theorem pointPairArg_at_I (z : ℍ) :
    pointPairArg (dist z UpperHalfPlane.I) = ‖(z : ℂ) - Complex.I‖ ^ 2 / z.im := by
  rw [pointPairArg, UpperHalfPlane.cosh_dist', Complex.sq_norm, Complex.normSq_apply]
  simp only [UpperHalfPlane.I_re, UpperHalfPlane.I_im, Complex.sub_re, Complex.sub_im,
    Complex.I_re, Complex.I_im, sub_zero, one_pow, mul_one]
  change 2 * ((z.re ^ 2 + z.im ^ 2 + 1) / (2 * z.im) - 1) =
    (z.re * z.re + (z.im - 1) * (z.im - 1)) / z.im
  field_simp [z.im_ne_zero] <;> ring

/-- Height, inverse height, and the Euclidean radius on the cutoff disk. -/
theorem cutoff_comparisons (z : ℍ) {U : ℝ}
    (hz : pointPairArg (dist z UpperHalfPlane.I) ≤ U) :
    z.im ≤ U + 2 ∧ 1 / z.im ≤ U + 2 ∧
      ‖(z : ℂ) - Complex.I‖ ^ 2 ≤ U * (U + 2) ∧
      ‖(z : ℂ) - Complex.I‖ ^ 2 / (U + 2) ≤ pointPairArg (dist z UpperHalfPlane.I) := by
  have hU := (pointPairArg_nonneg (dist z UpperHalfPlane.I)).trans hz
  rw [pointPairArg_at_I] at hz ⊢
  have hrad := (div_le_iff₀ z.im_pos).mp hz
  have hrad' := hrad
  rw [Complex.sq_norm, Complex.normSq_apply] at hrad'
  simp only [Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im, sub_zero] at hrad'
  change z.re * z.re + (z.im - 1) * (z.im - 1) ≤ U * z.im at hrad'
  have hquad : z.im ^ 2 + 1 ≤ (U + 2) * z.im := by
    nlinarith [sq_nonneg z.re]
  have hsum := (div_le_iff₀ z.im_pos).2 hquad
  have heq : (z.im ^ 2 + 1) / z.im = z.im + 1 / z.im := by
    field_simp [z.im_ne_zero] <;> ring
  rw [heq] at hsum
  have him : z.im ≤ U + 2 := by linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1) z.im_pos.le]
  have hinv : 1 / z.im ≤ U + 2 := by linarith [z.im_pos]
  exact ⟨him, hinv, hrad.trans (mul_le_mul_of_nonneg_left him hU),
    div_le_div_of_nonneg_left (sq_nonneg _) z.im_pos him⟩

end Bolza.SpectralTrace.AbelHalfTestUpperGeometry

#print axioms Bolza.SpectralTrace.AbelHalfTestUpperGeometry.pointPairArg_at_I
#print axioms Bolza.SpectralTrace.AbelHalfTestUpperGeometry.cutoff_comparisons
