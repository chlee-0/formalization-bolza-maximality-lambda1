/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCayleySchwarz
public import Bolza.ThinPartFermi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorSignedCayley

open Bolza.ThinPartCayleySchwarz
open scoped UpperHalfPlane ComplexConjugate

/-- The vertical axis in the normalized half-plane. -/
def vertical : Set ℍ := {w | w.re = 0}

private theorem inverseExpr_re_on_axis (p : ℍ) (hp : p.re = 0) (u : ℂ) :
    (inverseExpr p u).re = (-2 * p.im * u.im) / Complex.normSq (1 - u) := by
  rw [inverseExpr, Complex.div_re]
  congr 1
  simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.one_re, Complex.one_im, UpperHalfPlane.coe_im,
    UpperHalfPlane.coe_re, hp]
  ring

/-- In a Cayley chart centered on the vertical axis, the signed Fermi
radius is the inverse hyperbolic sine of the disk's signed height. -/
theorem sinh_radius_toDisk (p w : ℍ) (hp : p.re = 0) :
    Real.sinh (ThinPartFermi.radius w) =
      -2 * (toDisk p w).im / (1 - Complex.normSq (toDisk p w)) := by
  let u := toDisk p w
  have hu : ‖u‖ < 1 := toDisk_lt p w
  have hdenom : Complex.normSq (1 - u) ≠ 0 :=
    (Complex.normSq_pos.mpr (one_sub_ne u hu)).ne'
  have hgap : 1 - Complex.normSq u ≠ 0 := by
    rw [Complex.normSq_eq_norm_sq]
    have hn := (sq_lt_sq₀ (norm_nonneg u) zero_le_one).mpr hu
    exact (sub_pos.mpr (by simpa only [one_pow] using hn)).ne'
  have he : (w : ℂ) = inverseExpr p u := by
    rw [← fromDisk_coe p u hu]
    exact (congrArg UpperHalfPlane.coe (fromDisk_toDisk p w)).symm
  have hr : w.re = (-2 * p.im * u.im) / Complex.normSq (1 - u) :=
    (congrArg Complex.re he).trans (inverseExpr_re_on_axis p hp u)
  have hi : w.im = p.im * (1 - Complex.normSq u) / Complex.normSq (1 - u) :=
    (congrArg Complex.im he).trans (inverseExpr_im p u)
  rw [ThinPartFermi.radius, Real.sinh_arsinh]
  change w.re / w.im = -2 * u.im / (1 - Complex.normSq u)
  rw [hr, hi]
  field_simp [hdenom, hgap, p.im_ne_zero]
  <;> ring

end Bolza.HyperellipticQuotientG9SeparatorSignedCayley
