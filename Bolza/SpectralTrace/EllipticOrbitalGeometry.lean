/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartUniformizingAction
import Bolza.SpectralTrace.AbelInversionTest
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalGeometry

open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open AbelInversionTest

def trace (A : SL(2, ℝ)) : ℝ := Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ)

def alpha (A : SL(2, ℝ)) : ℝ := trace A ^ 2 / 2 - 1

def scale (A : SL(2, ℝ)) : ℝ := 2 * (1 - alpha A)

theorem trace_eq (A : SL(2, ℝ)) : trace A = A 0 0 + A 1 1 :=
  Matrix.trace_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ)

theorem scale_pos {A : SL(2, ℝ)} (hA : |trace A| < 2) : 0 < scale A := by
  have h := abs_lt.mp hA
  have hh := mul_pos (show 0 < 2 - trace A by linarith) (show 0 < 2 + trace A by linarith)
  unfold scale alpha
  nlinarith only [hh]

private def denom (A : SL(2, ℝ)) (z : ℍ) : ℂ := (A 1 0 : ℂ) * z + (A 1 1 : ℂ)

private theorem denom_ne (A : SL(2, ℝ)) (z : ℍ) : denom A z ≠ 0 :=
  UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ A) z

private theorem mobius (A : SL(2, ℝ)) (z : ℍ) :
    (↑(A • z) : ℂ) = ((A 0 0 : ℂ) * z + (A 0 1 : ℂ)) / denom A z := by
  simp only [UpperHalfPlane.coe_specialLinearGroup_apply, Algebra.algebraMap_self_apply, denom]

private theorem height (A : SL(2, ℝ)) (z : ℍ) :
    (A • z).im = z.im / Complex.normSq (denom A z) := by
  change ((Matrix.SpecialLinearGroup.mapGL ℝ A) • z).im = _
  rw [UpperHalfPlane.im_smul_eq_div_normSq, Matrix.SpecialLinearGroup.det_mapGL,
    Units.val_one, abs_one, one_mul]
  change z.im / Complex.normSq
    ((algebraMap ℝ ℝ (A 1 0) : ℂ) * z + (algebraMap ℝ ℝ (A 1 1) : ℂ)) = _
  simp only [Algebra.algebraMap_self_apply, denom]

theorem fixed_entries {A : SL(2, ℝ)} {p : ℍ} (hp : A • p = p) :
    A 0 0 - A 1 1 = 2 * A 1 0 * p.re ∧ A 0 1 = -A 1 0 * (p.re ^ 2 + p.im ^ 2) := by
  have h := (div_eq_iff (denom_ne A p)).mp ((mobius A p).symm.trans
    (congrArg (fun z : ℍ => (z : ℂ)) hp))
  have hr := congrArg Complex.re h
  have hi := congrArg Complex.im h
  simp only [denom, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero] at hr hi
  have hh : (A 0 0 - A 1 1 - 2 * A 1 0 * p.re) * p.im = 0 := by linear_combination hi
  have hdiag := (mul_eq_zero.mp hh).resolve_right p.im_ne_zero
  refine ⟨sub_eq_zero.mp hdiag, ?_⟩
  linear_combination hr - p.re * hdiag

theorem scale_eq {A : SL(2, ℝ)} {p : ℍ} (hp : A • p = p) :
    scale A = 4 * (A 1 0) ^ 2 * p.im ^ 2 := by
  have hdet := Matrix.SpecialLinearGroup.det_coe A
  rw [Matrix.det_fin_two] at hdet
  obtain ⟨hd, hb⟩ := fixed_entries hp
  unfold scale alpha
  rw [trace_eq]
  linear_combination -4 * hdet - (A 0 0 - A 1 1 + 2 * A 1 0 * p.re) * hd - 4 * A 1 0 * hb

private theorem mobius_difference {A : SL(2, ℝ)} {p : ℍ} (hp : A • p = p) (z : ℍ) :
    (z : ℂ) - (↑(A • z) : ℂ) =
      (A 1 0 : ℂ) * ((z : ℂ) - (p : ℂ)) * ((z : ℂ) - conj (p : ℂ)) / denom A z := by
  obtain ⟨hd, hb⟩ := fixed_entries hp
  have hd' : (A 0 0 : ℂ) - (A 1 1 : ℂ) = 2 * (A 1 0 : ℂ) * (p.re : ℂ) := by exact_mod_cast hd
  have hb' : (A 0 1 : ℂ) = -(A 1 0 : ℂ) * ((p.re : ℂ) ^ 2 + (p.im : ℂ) ^ 2) := by exact_mod_cast hb
  have hp₁ : (p : ℂ) + conj (p : ℂ) = 2 * (p.re : ℂ) := by
    apply Complex.ext <;> simp <;> ring
  have hp₂ : (p : ℂ) * conj (p : ℂ) = (p.re : ℂ) ^ 2 + (p.im : ℂ) ^ 2 := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
  rw [mobius]
  apply (eq_div_iff (denom_ne A z)).2
  rw [sub_mul, div_mul_cancel₀ _ (denom_ne A z)]
  unfold denom
  linear_combination -(z : ℂ) * hd' - hb' +
    (A 1 0 : ℂ) * (z : ℂ) * hp₁ - (A 1 0 : ℂ) * hp₂

private theorem arg_dist (z w : ℍ) :
    pointPairArg (dist z w) = Complex.normSq ((z : ℂ) - (w : ℂ)) / (z.im * w.im) := by
  rw [pointPairArg, UpperHalfPlane.cosh_dist, dist_eq_norm, Complex.normSq_eq_norm_sq]
  field_simp [z.im_ne_zero, w.im_ne_zero] <;> ring

private theorem norms_eq (p z : ℍ) :
    Complex.normSq ((z : ℂ) - (p : ℂ)) * Complex.normSq ((z : ℂ) - conj (p : ℂ)) =
      (2 * z.im * p.im) ^ 2 * Real.sinh (dist z p) ^ 2 := by
  rw [show Real.sinh (dist z p) ^ 2 = Real.cosh (dist z p) ^ 2 - 1 by
    linarith only [Real.cosh_sq_sub_sinh_sq (dist z p)], UpperHalfPlane.cosh_dist']
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im,
    UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  field_simp [z.im_ne_zero, p.im_ne_zero] <;> ring

/-- The point-pair argument at the fixed-point radius is the squared hyperbolic sine times the trace factor. -/
theorem displacement_arg {A : SL(2, ℝ)} {p : ℍ} (hp : A • p = p) (z : ℍ) :
    pointPairArg (dist z (A • z)) = scale A * Real.sinh (dist z p) ^ 2 := by
  have hd := (Complex.normSq_pos.mpr (denom_ne A z)).ne'
  rw [arg_dist, mobius_difference hp, height, Complex.normSq_div, Complex.normSq_mul,
    Complex.normSq_mul, Complex.normSq_ofReal, scale_eq hp,
    mul_assoc (A 1 0 * A 1 0), norms_eq]
  field_simp [hd, z.im_ne_zero] <;> ring

end Bolza.SpectralTrace.EllipticOrbitalGeometry
