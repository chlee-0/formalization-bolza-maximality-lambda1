/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
namespace Bolza.KYBall.BeltramiMatrix

open Matrix

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The negative of the coordinate matrix of complex conjugation followed by multiplication by ν. -/
def L (ν : ℂ) : Mat := !![-ν.re, -ν.im; -ν.im, ν.re]

def T (ν : ℂ) : Mat := 1 - L ν

def C (ν : ℂ) : Mat := (1 + L ν) * (T ν)⁻¹

theorem T_matrix (ν : ℂ) :
    T ν = !![1 + ν.re, ν.im; ν.im, 1 - ν.re] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [T, L, Matrix.one_apply] <;> ring

/-- The real coordinate matrix of the Beltrami map acts as z + ν conj z. -/
theorem T_coordinates (ν : ℂ) (x : Fin 2 → ℝ) :
    (⟨(T ν *ᵥ x) 0, (T ν *ᵥ x) 1⟩ : ℂ) =
      (⟨x 0, x 1⟩ : ℂ) + ν * star (⟨x 0, x 1⟩ : ℂ) := by
  apply Complex.ext <;>
    simp [T_matrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Complex.mul_re,
      Complex.mul_im, Complex.star_def] <;> ring

theorem L_transpose (ν : ℂ) : (L ν).transpose = L ν := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem L_trace (ν : ℂ) : (L ν).trace = 0 := by
  simp [Matrix.trace, L, Fin.sum_univ_two]

theorem L_sq (ν : ℂ) : L ν * L ν = ‖ν‖ ^ 2 • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [L, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply] <;> ring

theorem T_det (ν : ℂ) : (T ν).det = 1 - ‖ν‖ ^ 2 := by
  rw [T_matrix, Matrix.det_fin_two_of, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

theorem T_mul_add (ν : ℂ) : T ν * (1 + L ν) = (1 - ‖ν‖ ^ 2) • (1 : Mat) := by
  have h : (1 - L ν) * (1 + L ν) = 1 - L ν * L ν := by
    rw [sub_mul, one_mul, mul_add, mul_one]
    abel
  rw [T, h, L_sq, sub_smul, one_smul]

theorem det_pos (ν : ℂ) (hν : ‖ν‖ < 1) : 0 < 1 - ‖ν‖ ^ 2 := by
  have h := mul_pos (sub_pos.mpr hν) (by linarith [norm_nonneg ν] : 0 < 1 + ‖ν‖)
  nlinarith

theorem T_inv (ν : ℂ) (hν : ‖ν‖ < 1) :
    (T ν)⁻¹ = (1 - ‖ν‖ ^ 2)⁻¹ • (1 + L ν) := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.mul_smul, T_mul_add, smul_smul, inv_mul_cancel₀ (det_pos ν hν).ne', one_smul]

theorem C_eq_two (ν : ℂ) (hν : ‖ν‖ < 1) : C ν = (2 : ℝ) • (T ν)⁻¹ - 1 := by
  have hsum : (1 + L ν : Mat) = (2 : ℝ) • (1 : Mat) - T ν := by
    rw [T, two_smul]
    abel
  rw [C, hsum, sub_mul, Matrix.smul_mul, one_mul, Matrix.mul_nonsing_inv]
  rw [T_det]
  exact isUnit_iff_ne_zero.mpr (det_pos ν hν).ne'

theorem C_eq_det_inv_sq (ν : ℂ) (hν : ‖ν‖ < 1) :
    C ν = (1 - ‖ν‖ ^ 2) • ((T ν)⁻¹ ^ 2) := by
  have hplus : (1 + L ν : Mat) = (1 - ‖ν‖ ^ 2) • (T ν)⁻¹ := by
    rw [T_inv ν hν, smul_smul, mul_inv_cancel₀ (det_pos ν hν).ne', one_smul]
  calc
    C ν = (1 + L ν) * (T ν)⁻¹ := rfl
    _ = (1 - ‖ν‖ ^ 2) • ((T ν)⁻¹ ^ 2) := by
      rw [pow_two ((T ν)⁻¹), ← Matrix.smul_mul, ← hplus]

end Bolza.KYBall.BeltramiMatrix
