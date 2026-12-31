/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticCover
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticRadius

open Complex ComplexConjugate
open SlitQuadraticCover (point)

private theorem inv_unit {u : ℂ} (hu : normSq u = 1) : u⁻¹ = conj u := by
  apply inv_eq_of_mul_eq_one_right
  rw [Complex.mul_conj']
  have h : ‖u‖ ^ 2 = (1 : ℝ) := (normSq_eq_norm_sq u).symm.trans hu
  exact_mod_cast h

private theorem radial_identity (r : ℝ) (hr : r ≠ 0) :
    (r + r⁻¹) ^ 2 = (r - r⁻¹) ^ 2 + 4 := by
  calc
    _ = (r - r⁻¹) ^ 2 + 4 * (r * r⁻¹) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hr, mul_one]

/-- The squared modulus of the base point is affine in the square of
the nonnegative radial readout on the outer bank. -/
theorem normSq_point_first (a r : ℝ) (hr : r ≠ 0) {u : ℂ} (hu : normSq u = 1) :
    normSq (point (a : ℂ) ((r : ℂ) * u)).1 =
      a ^ 2 * (u.re ^ 2 + ((r - r⁻¹) / 2) ^ 2) := by
  have hi : ((r : ℂ) * u)⁻¹ = ((r⁻¹ : ℝ) : ℂ) * conj u := by
    rw [mul_inv_rev, inv_unit hu, ofReal_inv, mul_comm]
  have he : (point (a : ℂ) ((r : ℂ) * u)).1 =
      ((a / 2 : ℝ) : ℂ) * ((r : ℂ) * u + ((r⁻¹ : ℝ) : ℂ) * conj u) := by
    change (a : ℂ) * ((r : ℂ) * u + ((r : ℂ) * u)⁻¹) / 2 = _
    rw [hi, ofReal_div, ofReal_ofNat]
    ring
  have hunit : u.re ^ 2 + u.im ^ 2 = 1 := by
    simpa only [normSq_apply, pow_two] using hu
  rw [he]
  simp only [normSq_apply, mul_re, mul_im, ofReal_re, ofReal_im, add_re, add_im, conj_re, conj_im,
    zero_mul, mul_zero, sub_zero, zero_add, add_zero]
  calc
    _ = a ^ 2 / 4 * ((r + r⁻¹) ^ 2 * u.re ^ 2 + (r - r⁻¹) ^ 2 * u.im ^ 2) := by ring
    _ = _ := by
      rw [radial_identity r hr]
      linear_combination (a ^ 2 / 4 * (r - r⁻¹) ^ 2) * hunit

theorem im_point_first (a r : ℝ) {u : ℂ} (hu : normSq u = 1) :
    (point (a : ℂ) ((r : ℂ) * u)).1.im = a * (r - r⁻¹) * u.im / 2 := by
  have hi : ((r : ℂ) * u)⁻¹ = ((r⁻¹ : ℝ) : ℂ) * conj u := by
    rw [mul_inv_rev, inv_unit hu, ofReal_inv, mul_comm]
  have he : (point (a : ℂ) ((r : ℂ) * u)).1 =
      ((a / 2 : ℝ) : ℂ) * ((r : ℂ) * u + ((r⁻¹ : ℝ) : ℂ) * conj u) := by
    change (a : ℂ) * ((r : ℂ) * u + ((r : ℂ) * u)⁻¹) / 2 = _
    rw [hi, ofReal_div, ofReal_ofNat]
    ring
  rw [he]
  simp only [mul_im, ofReal_re, ofReal_im, add_im, conj_im, zero_mul, add_zero] <;> ring

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticRadius
