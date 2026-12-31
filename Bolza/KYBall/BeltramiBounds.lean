/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYBall.BeltramiMatrix
public import Bolza.NonlinearEnergy
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Tactic.FieldSimp

@[expose] public section
noncomputable section
namespace Bolza.KYBall.BeltramiBounds

open Matrix Bolza.KYBall.BeltramiMatrix

private theorem plus_isHermitian (ν : ℂ) : (1 + L ν).IsHermitian := by
  have hL : (L ν).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, L_transpose]
  exact Matrix.isHermitian_one.add hL

theorem C_isHermitian (ν : ℂ) (hν : ‖ν‖ < 1) : (C ν).IsHermitian := by
  have hplus := plus_isHermitian ν
  change (1 + L ν : Mat).conjTranspose = 1 + L ν at hplus
  unfold Matrix.IsHermitian
  simp only [C_eq_two ν hν, T_inv ν hν, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_smul, Matrix.conjTranspose_one, star_trivial, hplus]

/-- Wirtinger covector of the real coordinate vector. -/
def covector (x : Fin 2 → ℝ) : ℂ := ⟨x 0 / 2, -x 1 / 2⟩

private theorem covector_norm (x : Fin 2 → ℝ) : 4 * ‖covector x‖ ^ 2 = x ⬝ᵥ x := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [covector, dotProduct, Fin.sum_univ_two]
  <;> ring

private theorem plus_quadratic (ν : ℂ) (x : Fin 2 → ℝ) :
    x ⬝ᵥ ((1 + L ν) *ᵥ x) = x ⬝ᵥ x - 4 * (ν * covector x * covector x).re := by
  simp [L, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.one_apply,
    covector, Complex.mul_re, Complex.mul_im]
  <;> ring

/-- The KY coefficient agrees with the existing full two-dimensional Dirichlet density. -/
theorem C_quadratic_eq_density (ν : ℂ) (hν : ‖ν‖ < 1) (x : Fin 2 → ℝ) :
    x ⬝ᵥ (C ν *ᵥ x) = NonlinearEnergy.density ν (covector x) := by
  simp only [C_eq_two ν hν, T_inv ν hν, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, plus_quadratic]
  rw [← covector_norm x, NonlinearEnergy.density, NonlinearEnergy.norm_square]
  field_simp [(det_pos ν hν).ne']
  <;> ring

theorem C_quadratic_bounds (ν : ℂ) (hν : ‖ν‖ < 1) (x : Fin 2 → ℝ) :
    ((1 - ‖ν‖) / (1 + ‖ν‖)) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (C ν *ᵥ x) ∧
      x ⬝ᵥ (C ν *ᵥ x) ≤ ((1 + ‖ν‖) / (1 - ‖ν‖)) * (x ⬝ᵥ x) := by
  rw [C_quadratic_eq_density ν hν x, ← covector_norm x]
  exact NonlinearEnergy.density_bounds_self ν (covector x) hν

theorem C_eigenvalue_bounds (ν : ℂ) (hν : ‖ν‖ < 1) (l : ℝ) (x : Fin 2 → ℝ)
    (hx : x ≠ 0) (he : C ν *ᵥ x = l • x) :
    (1 - ‖ν‖) / (1 + ‖ν‖) ≤ l ∧ l ≤ (1 + ‖ν‖) / (1 - ‖ν‖) := by
  have hpos : 0 < x ⬝ᵥ x := by
    rw [← covector_norm]
    have hne : covector x ≠ 0 := by
      intro h
      apply hx
      have hr := congrArg Complex.re h
      have hi := congrArg Complex.im h
      have h0 : x 0 = 0 := by
        change x 0 / 2 = 0 at hr
        linarith
      have h1 : x 1 = 0 := by
        change -x 1 / 2 = 0 at hi
        linarith
      funext i
      fin_cases i
      · exact h0
      · exact h1
    positivity
  have h := C_quadratic_bounds ν hν x
  rw [he, dotProduct_smul, smul_eq_mul] at h
  exact ⟨le_of_mul_le_mul_right h.1 hpos, le_of_mul_le_mul_right h.2 hpos⟩

theorem plus_posSemidef (ν : ℂ) (hν : ‖ν‖ < 1) : (1 + L ν).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (plus_isHermitian ν)
  intro x
  rw [star_trivial, plus_quadratic, ← covector_norm]
  have hr := (abs_le.mp (NonlinearEnergy.product_re_bound ν (covector x))).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hν.le) (sq_nonneg ‖covector x‖)]

/-- Loewner comparison, expressed by positivity of the matrix difference. -/
theorem c_inv_le (ν : ℂ) (k : ℝ) (hk : ‖ν‖ ≤ k) (hk1 : k < 1) :
    ((1 + L ν) - (1 - k ^ 2) • (T ν)⁻¹).PosSemidef := by
  have hν := hk.trans_lt hk1
  have hd := det_pos ν hν
  have hscalar : 0 ≤ 1 - (1 - k ^ 2) * (1 - ‖ν‖ ^ 2)⁻¹ := by
    apply sub_nonneg.mpr
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hd).mpr
    have hsum := add_nonneg (le_trans (norm_nonneg ν) hk) (norm_nonneg ν)
    nlinarith [mul_nonneg (sub_nonneg.mpr hk) hsum]
  have he : (1 + L ν) - (1 - k ^ 2) • (T ν)⁻¹ =
      (1 - (1 - k ^ 2) * (1 - ‖ν‖ ^ 2)⁻¹) • (1 + L ν) := by
    simp only [T_inv ν hν, smul_smul, sub_smul, one_smul]
  rw [he]
  exact (plus_posSemidef ν hν).smul hscalar

end Bolza.KYBall.BeltramiBounds
