/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticCover

open Set

def punctured : Set ℂ := {w | w ≠ 0}

def quadratic (a : ℂ) : Set (ℂ × ℂ) := {p | p.2 ^ 2 = p.1 ^ 2 - a ^ 2}

/-- The first coordinate is the Joukowski map scaled by the branch offset. -/
def point (a w : ℂ) : ℂ × ℂ :=
  (a * (w + w⁻¹) / 2, a * (w - w⁻¹) / 2)

theorem point_inv (a w : ℂ) :
    point a w⁻¹ = ((point a w).1, -(point a w).2) := by
  apply Prod.ext
  · change a * (w⁻¹ + (w⁻¹)⁻¹) / 2 = a * (w + w⁻¹) / 2
    rw [inv_inv, add_comm w⁻¹ w]
  · change a * (w⁻¹ - (w⁻¹)⁻¹) / 2 = -(a * (w - w⁻¹) / 2)
    rw [inv_inv]
    ring

private theorem point_mem (a : ℂ) (w : punctured) : point a w.val ∈ quadratic a := by
  change (a * (w.val - w.val⁻¹) / 2) ^ 2 =
    (a * (w.val + w.val⁻¹) / 2) ^ 2 - a ^ 2
  have hw : w.val ≠ 0 := w.property
  field_simp [hw] <;> ring

private def parameter (a : ℂ) (p : quadratic a) : ℂ := (p.val.1 + p.val.2) / a

private theorem parameter_product (a : ℂ) (ha : a ≠ 0) (p : quadratic a) :
    parameter a p * ((p.val.1 - p.val.2) / a) = 1 := by
  have hp : p.val.2 ^ 2 = p.val.1 ^ 2 - a ^ 2 := p.property
  unfold parameter
  field_simp [ha]
  linear_combination -hp

private theorem parameter_ne_zero (a : ℂ) (ha : a ≠ 0) (p : quadratic a) :
    parameter a p ≠ 0 := by
  intro hz
  have h := parameter_product a ha p
  rw [hz, zero_mul] at h
  exact zero_ne_one h

private theorem parameter_point (a : ℂ) (ha : a ≠ 0) (w : punctured) :
    parameter a ⟨point a w.val, point_mem a w⟩ = w.val := by
  change (a * (w.val + w.val⁻¹) / 2 + a * (w.val - w.val⁻¹) / 2) / a = w.val
  have he :
      a * (w.val + w.val⁻¹) / 2 + a * (w.val - w.val⁻¹) / 2 = w.val * a := by
    ring
  rw [he, mul_div_cancel_right₀ _ ha]

private theorem point_parameter (a : ℂ) (ha : a ≠ 0) (p : quadratic a) :
    point a (parameter a p) = p.val := by
  have hi : (parameter a p)⁻¹ = (p.val.1 - p.val.2) / a :=
    inv_eq_of_mul_eq_one_right (parameter_product a ha p)
  apply Prod.ext
  · change a * (parameter a p + (parameter a p)⁻¹) / 2 = p.val.1
    rw [hi, parameter]
    field_simp [ha] <;> ring
  · change a * (parameter a p - (parameter a p)⁻¹) / 2 = p.val.2
    rw [hi, parameter]
    field_simp [ha] <;> ring

/-- The quadratic double cover is parametrized by a nonzero complex number.
The involution that negates the ordinate sends the parameter to its inverse. -/
def homeomorph (a : ℂ) (ha : a ≠ 0) : punctured ≃ₜ quadratic a where
  toFun w := ⟨point a w.val, point_mem a w⟩
  invFun p := ⟨parameter a p, parameter_ne_zero a ha p⟩
  left_inv w := Subtype.ext (parameter_point a ha w)
  right_inv p := Subtype.ext (point_parameter a ha p)
  continuous_toFun := by
    have hw : Continuous (fun w : punctured => w.val) := continuous_subtypeVal
    have hi := hw.inv₀ (fun w => w.property)
    exact (((continuous_const.mul (hw.add hi)).div_const 2).prodMk
      ((continuous_const.mul (hw.sub hi)).div_const 2)).subtype_mk _
  continuous_invFun := by
    have hp : Continuous (fun p : quadratic a => p.val) := continuous_subtypeVal
    exact ((hp.fst.add hp.snd).div_const a).subtype_mk _

theorem homeomorph_val (a : ℂ) (ha : a ≠ 0) (w : punctured) :
    (homeomorph a ha w).val = point a w.val := rfl

end Bolza.PaperSkeleton.BolzaFN.C7Theta.SlitQuadraticCover
