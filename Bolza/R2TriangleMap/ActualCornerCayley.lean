/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.EdgeSides
public import Bolza.ThinPartCayleySchwarz
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Signed side equations in the existing centered Cayley coordinate. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.ActualCornerCayley

open Complex Filter Topology
open scoped UpperHalfPlane ComplexConjugate
open Bolza.R2AOctagonGenerators.MatrixBase (a u)
open Bolza.R2EOctagonBelyiSide.CompactBisectors (modulusSq modulusSq_eq)
open Bolza.R2TriangleMap.EdgeSides
open Bolza.ThinPartCayleySchwarz (toDisk denominator_ne)

def denom (p z : ℍ) : ℝ := normSq ((z : ℂ) - conj (p : ℂ))

theorem denom_pos (p z : ℍ) : 0 < denom p z := normSq_pos.mpr (denominator_ne p z)

theorem im_toDisk (p z : ℍ) :
    (toDisk p z).im = -(2 * p.im * (z.re - p.re)) / denom p z := by
  rw [toDisk, div_im, ← sub_div, denom]
  congr 1
  simp only [sub_re, sub_im, conj_re, conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

private theorem re_toDisk (p z : ℍ) :
    (toDisk p z).re = (modulusSq z - modulusSq p - 2 * p.re * (z.re - p.re)) / denom p z := by
  rw [toDisk, div_re, ← add_div, denom, modulusSq_eq, modulusSq_eq]
  congr 1
  simp only [sub_re, sub_im, conj_re, conj_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]
  ring

private theorem im_shift_mul_toDisk (p z : ℍ) (l : ℝ) :
    (((l : ℂ) - conj (p : ℂ)) * toDisk p z).im =
      p.im * (modulusSq z - modulusSq p - 2 * l * (z.re - p.re)) / denom p z := by
  rw [mul_im, im_toDisk, re_toDisk, sub_re, sub_im, ofReal_re, ofReal_im,
    conj_re, conj_im, zero_sub, neg_neg, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im,
    ← mul_div_assoc,
    ← mul_div_assoc, ← add_div]
  congr 1
  ring

theorem re_toDisk_at_axis {p : ℍ} (hp : p.re = 0) (z : ℍ) :
    (toDisk p z).re = (modulusSq z - modulusSq p) / denom p z := by
  rw [re_toDisk, hp]
  ring

theorem im_radial_mul_toDisk {p : ℍ} (hp : radial p = 0) (z : ℍ) :
    (((a : ℂ) - conj (p : ℂ)) * toDisk p z).im = (a * p.im / denom p z) * radial z := by
  have hs (v : ℍ) : a * radial v = modulusSq v - 1 - 2 * a * v.re := by
    unfold radial
    rw [mul_sub, ← mul_assoc, a_mul_radial_factor, one_mul]
    ring
  have hbase : modulusSq p - 1 - 2 * a * p.re = 0 := by
    rw [← hs, hp, mul_zero]
  rw [im_shift_mul_toDisk, div_mul_eq_mul_div]
  congr 1
  linear_combination -p.im * hs z - p.im * hbase

theorem im_outer_mul_toDisk {p : ℍ} (hp : outer p = 0) (z : ℍ) :
    ((-conj (p : ℂ)) * toDisk p z).im = -(p.im / denom p z) * outer z := by
  have h := im_shift_mul_toDisk p z 0
  simp only [ofReal_zero, zero_sub, sub_zero, mul_zero, zero_mul, outer_eq hp] at h
  rw [h, neg_mul, div_mul_eq_mul_div, ← neg_div]
  unfold outer
  congr 1
  ring

/-- A rotated Cayley coordinate and signed equations for the two incident sides.
The unused side is strictly positive throughout a neighborhood of the corner. -/
structure WedgeSides (p : ℍ) (k : ℂ) (t : ℝ)
    (first second unused : ℍ → ℝ) : Prop where
  scalar_ne_zero : k ≠ 0
  signed_sides : ∀ z : ℍ, ∃ c d : ℝ, 0 < c ∧ 0 < d ∧
    (k * toDisk p z).im = c * first z ∧
    (k * toDisk p z).re - t * (k * toDisk p z).im = d * second z
  unused_pos : ∀ᶠ z in 𝓝 p, 0 < unused z

end Bolza.R2TriangleMap.ActualCornerCayley
