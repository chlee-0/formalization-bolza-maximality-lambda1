/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThetaFamily.Reflection
import Mathlib.Tactic.LinearCombination

@[expose] public section
noncomputable section

namespace Bolza.ThetaFamily.ReflectionNormal

open scoped UpperHalfPlane MatrixGroups
open HyperbolicPolygons.Coordinates HyperbolicPolygons.Lines
open ThetaFamily.Reflection
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)

private def numerator (L : GeodesicLine) (z : ℍ) : ℂ :=
  ⟨L.outward.2.1 + L.outward.2.2 - L.outward.1 * z.re, L.outward.1 * z.im⟩

private def denominator (L : GeodesicLine) (z : ℍ) : ℂ :=
  ⟨(L.outward.2.1 - L.outward.2.2) * z.re + L.outward.1,
    -(L.outward.2.1 - L.outward.2.2) * z.im⟩

private theorem reflect_coe (L : GeodesicLine) (z : ℍ) :
    (reflect L z : ℂ) = numerator L z / denominator L z := by
  change (nativeSL2 (reflectionMatrix L) (conjugation z) : ℂ) = _
  rw [nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [Algebra.algebraMap_self_apply]
  change ((L.outward.1 : ℂ) * (conjugation z : ℂ) +
      ((L.outward.2.1 + L.outward.2.2 : ℝ) : ℂ)) /
      (((-(L.outward.2.1 - L.outward.2.2) : ℝ) : ℂ) * (conjugation z : ℂ) +
        (L.outward.1 : ℂ)) = _
  have hre : (conjugation z).re = -z.re := rfl
  have him : (conjugation z).im = z.im := rfl
  congr 1 <;> apply Complex.ext <;>
    simp [numerator, denominator, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, hre, him] <;> ring

private theorem unit_equation (L : GeodesicLine) :
    L.outward.1^2 + (L.outward.2.1 - L.outward.2.2) *
      (L.outward.2.1 + L.outward.2.2) = 1 := by
  have h := L.unit
  unfold form at h
  linear_combination h

private theorem reflect_im (L : GeodesicLine) (z : ℍ) :
    (reflect L z).im = z.im / Complex.normSq (denominator L z) := by
  rw [← UpperHalfPlane.coe_im, reflect_coe, Complex.div_im, ← sub_div]
  congr 1
  change L.outward.1 * z.im *
        ((L.outward.2.1 - L.outward.2.2) * z.re + L.outward.1) -
      (L.outward.2.1 + L.outward.2.2 - L.outward.1 * z.re) *
        (-(L.outward.2.1 - L.outward.2.2) * z.im) = z.im
  linear_combination z.im * unit_equation L

private theorem reflect_re_mul (L : GeodesicLine) (z : ℍ) :
    (reflect L z).re * Complex.normSq (denominator L z) =
      z.re - L.outward.1 * (form (coord z) L.outward * (2 * z.im)) := by
  have hne : Complex.normSq (denominator L z) ≠ 0 := by
    intro h
    have h' := reflect_im L z
    rw [h, div_zero] at h'
    exact (reflect L z).im_ne_zero h'
  rw [← UpperHalfPlane.coe_re, reflect_coe, Complex.div_re, ← add_div, div_mul_cancel₀ _ hne,
    form_coord_affine]
  change (L.outward.2.1 + L.outward.2.2 - L.outward.1 * z.re) *
        ((L.outward.2.1 - L.outward.2.2) * z.re + L.outward.1) +
      (L.outward.1 * z.im) * (-(L.outward.2.1 - L.outward.2.2) * z.im) = _
  linear_combination z.re * unit_equation L

private theorem normSq_add_sub (L : GeodesicLine) (z : ℍ) (s : ℝ) :
    Complex.normSq (numerator L z) + s * Complex.normSq (denominator L z) =
      z.re^2 + z.im^2 + s -
        ((1 - s) * L.outward.2.1 + (1 + s) * L.outward.2.2) *
          (form (coord z) L.outward * (2 * z.im)) := by
  rw [form_coord_affine]
  simp only [Complex.normSq_apply, numerator, denominator]
  linear_combination (z.re^2 + z.im^2 + s) * unit_equation L

/-- The fractional-linear formula realizes the Minkowski reflection with
the specified outward unit normal. -/
theorem coord_reflect (L : GeodesicLine) (z : ℍ) :
    coord (reflect L z) = coord z - (2 * form (coord z) L.outward) • L.outward := by
  let w := reflect L z
  let W := Complex.normSq (denominator L z)
  have hi : w.im = z.im / W := reflect_im L z
  have hW : W ≠ 0 := by
    intro h
    rw [h, div_zero] at hi
    exact w.im_ne_zero hi
  have hQ : (w.re^2 + w.im^2) * W = Complex.normSq (numerator L z) := by
    calc
      _ = Complex.normSq (w : ℂ) * W := by
        simp [Complex.normSq_apply, pow_two]
      _ = _ := by
        rw [show (w : ℂ) = numerator L z / denominator L z from reflect_coe L z,
          map_div₀, div_mul_cancel₀ _ hW]
  have he (s : ℝ) :
      (w.re^2 + w.im^2 + s) / (2 * w.im) =
        (z.re^2 + z.im^2 + s) / (2 * z.im) -
          form (coord z) L.outward *
            ((1 - s) * L.outward.2.1 + (1 + s) * L.outward.2.2) := by
    have h := normSq_add_sub L z s
    change Complex.normSq (numerator L z) + s * W = _ at h
    calc
      _ = ((w.re^2 + w.im^2 + s) * W) / (2 * z.im) := by
        rw [hi]
        field_simp [z.im_ne_zero, hW] <;> ring
      _ = _ := by
        rw [add_mul, hQ, h, sub_div]
        field_simp [z.im_ne_zero] <;> ring
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · change w.re / w.im = z.re / z.im - (2 * form (coord z) L.outward) * L.outward.1
    have h := reflect_re_mul L z
    change w.re * W = _ at h
    calc
      _ = (w.re * W) / z.im := by rw [hi, div_div_eq_mul_div]
      _ = _ := by
        rw [h, sub_div]
        field_simp [z.im_ne_zero] <;> ring
  · change (w.re^2 + w.im^2 - 1) / (2 * w.im) =
      (z.re^2 + z.im^2 - 1) / (2 * z.im) - (2 * form (coord z) L.outward) * L.outward.2.1
    convert he (-1) using 1 <;> ring
  · change (w.re^2 + w.im^2 + 1) / (2 * w.im) =
      (z.re^2 + z.im^2 + 1) / (2 * z.im) - (2 * form (coord z) L.outward) * L.outward.2.2
    convert he 1 using 1 <;> ring

theorem reflect_form (L : GeodesicLine) (z : ℍ) :
    form (coord (reflect L z)) L.outward = -form (coord z) L.outward := by
  rw [coord_reflect, form_sub_left, form_smul_left, L.unit]
  ring

theorem reflect_fixed (L : GeodesicLine) {z : ℍ} (hz : z ∈ L.carrier) :
    reflect L z = z := by
  change form (coord z) L.outward = 0 at hz
  apply coord_injective
  rw [coord_reflect, hz, mul_zero, zero_smul, sub_zero]

theorem reflect_involutive (L : GeodesicLine) : Function.Involutive (reflect L) := by
  intro z
  apply coord_injective
  rw [coord_reflect L (reflect L z), reflect_form, coord_reflect, mul_neg, neg_smul,
    sub_neg_eq_add, sub_add_cancel]

theorem reflect_lt_iff (L : GeodesicLine) (z : ℍ) :
    form (coord (reflect L z)) L.outward < 0 ↔ 0 < form (coord z) L.outward := by
  rw [reflect_form, neg_lt_zero]

theorem reflect_gt_iff (L : GeodesicLine) (z : ℍ) :
    0 < form (coord (reflect L z)) L.outward ↔ form (coord z) L.outward < 0 := by
  rw [reflect_form, neg_pos]

end Bolza.ThetaFamily.ReflectionNormal
