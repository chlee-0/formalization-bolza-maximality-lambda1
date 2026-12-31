/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2EOctagonBelyiSide.Points
public import Bolza.ThinPartCayleySchwarz
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The signed rotation in the centered Cayley coordinate. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2EOctagonBelyiSide.CenterRotation

open scoped UpperHalfPlane MatrixGroups ComplexConjugate
open Bolza.R2AOctagonGenerators.MatrixBase (R theta coe_rotation)
open Bolza.R2EOctagonBelyiSide.Action (r)
open Bolza.R2EOctagonBelyiSide.Points (center)
open ThinPartCayleySchwarz (toDisk)
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)

theorem cayley_rotation (t : ℝ) (z : ℍ) :
    toDisk center (nativeSL2 (R2AOctagonGenerators.MatrixBase.rotation t) z : ℂ) =
      Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) * toDisk center z := by
  let g := R2AOctagonGenerators.MatrixBase.rotation t
  let v := (z : ℂ)
  let c : ℂ := Real.cos t
  let s : ℂ := Real.sin t
  let N := c * v + s
  let D := -s * v + c
  let A := Complex.exp ((t : ℂ) * Complex.I)
  let B := Complex.exp (((-t : ℝ) : ℂ) * Complex.I)
  have hD : D ≠ 0 := by
    have he : (g 1 0 : ℂ) * (z : ℂ) + (g 1 1 : ℂ) ≠ 0 :=
      UpperHalfPlane.denom_ne_zero (Matrix.SpecialLinearGroup.mapGL ℝ g) z
    simpa [g, D, v, c, s, coe_rotation] using he
  have hz : (nativeSL2 g z : ℂ) = N / D := by
    rw [nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
    simp [Algebra.algebraMap_self_apply, g, N, D, v, c, s, coe_rotation]
  have hA : A = c + Complex.I * s := by
    dsimp [A, c, s]
    rw [Complex.exp_ofReal_mul_I, mul_comm (Real.sin t : ℂ) Complex.I]
  have hB : B = c - Complex.I * s := by
    dsimp [B, c, s]
    rw [Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hnum : N - Complex.I * D = A * (v - Complex.I) := by
    rw [hA]
    dsimp only [N, D]
    linear_combination s * Complex.I_sq
  have hden : N + Complex.I * D = B * (v + Complex.I) := by
    rw [hB]
    dsimp only [N, D]
    linear_combination s * Complex.I_sq
  have hsub : N / D - Complex.I = (N - Complex.I * D) / D := by
    rw [sub_div N (Complex.I * D) D, mul_div_cancel_right₀ _ hD]
  have hadd : N / D + Complex.I = (N + Complex.I * D) / D := by
    rw [add_div N (Complex.I * D) D, mul_div_cancel_right₀ _ hD]
  have hquot : A / B = Complex.exp (((2 * t : ℝ) : ℂ) * Complex.I) := by
    dsimp only [A, B]
    rw [← Complex.exp_sub]
    congr 1
    push_cast <;> ring
  change toDisk center (nativeSL2 g z : ℂ) = _
  unfold toDisk
  rw [show (center : ℂ) = Complex.I from rfl, Complex.conj_I, hz]
  simp only [sub_neg_eq_add]
  rw [hsub, hadd, div_div_div_cancel_right₀ hD, hnum, hden, ← div_mul_div_comm, hquot]

theorem cayley_center_generator (z : ℍ) :
    toDisk center ((r : ℍ ≃ᵢ ℍ) z : ℂ) =
      Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * Complex.I) * toDisk center z := by
  change toDisk center (nativeSL2 R z : ℂ) = _
  rw [R, cayley_rotation, show 2 * theta = Real.pi / 4 by unfold theta; ring]

end Bolza.R2EOctagonBelyiSide.CenterRotation
