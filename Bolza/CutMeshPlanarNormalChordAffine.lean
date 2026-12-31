/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChordLine
import Mathlib.Tactic.Ring

@[expose] public section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChordAffine

open CutMeshPlanarNormalChordLine

theorem chordSide_affine_combination (p q x y : ℂ) (a b : ℝ) (hab : a + b = 1) :
    chordSide p q (a • x + b • y) = a * chordSide p q x + b * chordSide p q y := by
  have hc : (a : ℂ) + (b : ℂ) = 1 := by
    rw [← Complex.ofReal_add, hab, Complex.ofReal_one]
  have he : a • x + b • y - p = (a : ℂ) * (x - p) + (b : ℂ) * (y - p) := by
    simp only [Complex.real_smul]
    calc
      (a : ℂ) * x + (b : ℂ) * y - p =
          (a : ℂ) * x + (b : ℂ) * y - ((a : ℂ) + (b : ℂ)) * p := by rw [hc, one_mul]
      _ = _ := by ring
  simp only [chordSide, he, add_div, mul_div_assoc, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]

end Bolza.CutMeshPlanarNormalChordAffine
