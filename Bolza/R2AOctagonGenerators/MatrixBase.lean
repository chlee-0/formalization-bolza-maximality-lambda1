/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.BolzaQuaternionOrder
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The real matrix lifts, with the quaternion order's square root. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.R2AOctagonGenerators.MatrixBase

open scoped MatrixGroups
open Matrix.SpecialLinearGroup

def theta : ℝ := Real.pi / 8
def a : ℝ := 1 + Real.sqrt 2
abbrev b : ℝ := Bolza.BolzaQuaternionOrder.sB
def u : ℝ := a + b
def uInv : ℝ := a - b

theorem u_mul_uInv : u * uInv = 1 := by
  unfold u uInv a
  linear_combination Bolza.BolzaQuaternionOrder.sqrt2_mul - Bolza.BolzaQuaternionOrder.sB_mul

theorem uInv_eq_inv : uInv = u⁻¹ := by
  have hu : u ≠ 0 := by
    intro h
    have hprod := u_mul_uInv
    rw [h, zero_mul] at hprod
    exact zero_ne_one hprod
  calc
    uInv = (u⁻¹ * u) * uInv := by rw [inv_mul_cancel₀ hu, one_mul]
    _ = u⁻¹ := by rw [mul_assoc, u_mul_uInv, mul_one]

theorem matrix_eq_of_entries {x₀ x₁ x₂ x₃ y₀ y₁ y₂ y₃ : ℝ}
    (h₀ : x₀ = y₀) (h₁ : x₁ = y₁) (h₂ : x₂ = y₂) (h₃ : x₃ = y₃) :
    !![x₀, x₁; x₂, x₃] = !![y₀, y₁; y₂, y₃] := by
  rw [h₀, h₁, h₂, h₃]

/-- The lift of the rotation through angle `2 * t` about `i`. -/
def rotation (t : ℝ) : SL(2, ℝ) :=
  ⟨!![Real.cos t, Real.sin t; -Real.sin t, Real.cos t], by
    rw [Matrix.det_fin_two_of]
    linear_combination Real.cos_sq_add_sin_sq t⟩

@[simp] theorem coe_rotation (t : ℝ) :
    (rotation t : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.cos t, Real.sin t; -Real.sin t, Real.cos t] := rfl

theorem rotation_mul (x y : ℝ) : rotation x * rotation y = rotation (x + y) := by
  apply Subtype.ext
  simp only [coe_mul, coe_rotation, Matrix.mul_fin_two, Real.cos_add, Real.sin_add]
  apply matrix_eq_of_entries <;> ring

theorem rotation_zero : rotation 0 = 1 := by
  apply Subtype.ext
  rw [coe_rotation, coe_one, Matrix.one_fin_two, Real.cos_zero, Real.sin_zero, neg_zero]

theorem rotation_inv (t : ℝ) : (rotation t)⁻¹ = rotation (-t) := by
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [rotation_mul, add_neg_cancel, rotation_zero]

theorem rotation_pow (t : ℝ) (n : ℕ) : rotation t ^ n = rotation ((n : ℝ) * t) := by
  induction n with
  | zero => simp [rotation_zero]
  | succ n ih =>
    rw [pow_succ, ih, rotation_mul, Nat.cast_succ]
    congr 1
    ring

def R : SL(2, ℝ) := rotation theta

def H : SL(2, ℝ) :=
  ⟨!![0, -u; uInv, 0], by rw [Matrix.det_fin_two_of, mul_zero, neg_mul, zero_sub,
    neg_neg, u_mul_uInv]⟩

def D : SL(2, ℝ) :=
  ⟨!![u, 0; 0, uInv], by rw [Matrix.det_fin_two_of, mul_zero, sub_zero, u_mul_uInv]⟩

@[simp] theorem coe_H : (H : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -u; uInv, 0] := rfl
@[simp] theorem coe_D : (D : Matrix (Fin 2) (Fin 2) ℝ) = !![u, 0; 0, uInv] := rfl

end Bolza.R2AOctagonGenerators.MatrixBase
