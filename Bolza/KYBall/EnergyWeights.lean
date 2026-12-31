/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EnergyIntegral
import Bolza.KYBall.WeightBounds
import Bolza.KYBall.WeightedTrace

noncomputable section

namespace Bolza.KYBall.EnergyWeights

open EnergyIntegral Matrix
open scoped BigOperators ComplexConjugate

def baseForm : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ base
    (by intros; simp [base, add_mul, Complex.add_re] <;> ring)
    (by intros; simp [base, Complex.real_smul, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring)
    (by intros; simp [base, mul_add, Complex.add_re] <;> ring)
    (by intros; simp [base, Complex.real_smul, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring)

def linForm (ν : ℂ) : LinearMap.BilinForm ℝ ℂ :=
  LinearMap.mk₂ ℝ (lin ν)
    (by intros; simp [lin, mul_add, add_mul, Complex.add_re] <;> ring)
    (by intros; simp [lin, Complex.real_smul, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring)
    (by intros; simp [lin, mul_add, Complex.add_re] <;> ring)
    (by intros; simp [lin, Complex.real_smul, Complex.mul_re, Complex.mul_im, smul_eq_mul] <;> ring)

private theorem plus_apply (ν a b : ℂ) : (baseForm + linForm ν) a b = plus ν a b := rfl

private theorem inv_apply (ν a b : ℂ) :
    ((1 - ‖ν‖ ^ 2)⁻¹ • (baseForm + linForm ν)) a b = inv ν a b := by
  change (1 - ‖ν‖ ^ 2)⁻¹ * plus ν a b = plus ν a b / (1 - ‖ν‖ ^ 2)
  exact (div_eq_inv_mul _ _).symm

private theorem coord_plus (ν a : ℂ) :
    dotProduct (coords a) ((1 + BeltramiMatrix.L ν) *ᵥ coords a) = plus ν a a := by
  simp [coords, plus, base, lin, BeltramiMatrix.L, Matrix.add_apply, Matrix.one_apply,
    dotProduct, Matrix.mulVec, Fin.sum_univ_two, Complex.mul_re, Complex.mul_im]
  <;> ring

theorem inverse_comparison (ν : ℂ) (k : ℝ) (hk : ‖ν‖ ≤ k) (hk1 : k < 1)
    (W : Weight) (hW : W.PosSemidef) (z : Fin 3 → ℂ) :
    (1 - k ^ 2) * pairAt W (inv ν) z z ≤ pairAt W (plus ν) z z := by
  let Q : LinearMap.BilinForm ℝ ℂ := baseForm + linForm ν
  let N : LinearMap.BilinForm ℝ ℂ := (1 - ‖ν‖ ^ 2)⁻¹ • Q
  have h := WeightedTrace.le_weighted hW N Q z (1 - k ^ 2) (by
    intro a
    change (1 - k ^ 2) * N a a ≤ plus ν a a
    rw [show N a a = inv ν a a from inv_apply ν a a]
    have hp := (BeltramiBounds.c_inv_le ν k hk hk1).dotProduct_mulVec_nonneg (coords a)
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, BeltramiMatrix.T_inv ν (hk.trans_lt hk1), coord_plus] at hp
    change (1 - k ^ 2) * (plus ν a a / (1 - ‖ν‖ ^ 2)) ≤ plus ν a a
    rw [div_eq_inv_mul]
    exact sub_nonneg.mp hp)
  simpa only [WeightedTrace.pair, pairAt, N, Q, inv_apply, plus_apply] using h

private theorem lengthWeight_psd (e : Fin 3 → ℝ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
    (Weights.length e • (1 : Weight) + ε • Weights.U e).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    ((Matrix.isHermitian_one.smul (show IsSelfAdjoint (Weights.length e) from star_trivial _)).add
      ((Weights.U_isHermitian e).smul (show IsSelfAdjoint ε from star_trivial _)))
  intro a
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have ha : dotProduct a a = Weights.length a ^ 2 := by
    rw [Weights.length_sq]
    simp only [dotProduct, pow_two]
  rw [ha]
  obtain h | h := hε <;> rw [h] <;>
    linarith only [(abs_le.mp (WeightBounds.abs_U_quadratic_le e a)).1,
      (abs_le.mp (WeightBounds.abs_U_quadratic_le e a)).2]

private theorem pairAt_scale_add (d ε : ℝ) (U : Weight) (B : ℂ → ℂ → ℝ) (z : Fin 3 → ℂ) :
    pairAt (d • (1 : Weight) + ε • U) B z z =
      d * pairAt 1 B z z + ε * pairAt U B z z := by
  simp only [pairAt, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, Finset.mul_sum]
  simp only [mul_assoc]

theorem weight_removal (ν : ℂ) (k : ℝ) (hk : ‖ν‖ ≤ k)
    (e : Fin 3 → ℝ) (z : Fin 3 → ℂ) :
    pairAt (Weights.U e) (lin ν) z z ≤ k * Weights.length e * pairAt 1 base z z := by
  have bound (a : ℂ) : |lin ν a a| ≤ k * base a a :=
    (lin_self_bound ν a).trans (mul_le_mul_of_nonneg_right hk (by rw [base_self]; positivity))
  have hP := WeightedTrace.le_weighted (lengthWeight_psd e 1 (Or.inl rfl))
    (linForm ν) (k • baseForm) z 1
    (by
      intro a
      change 1 * lin ν a a ≤ k * base a a
      simpa only [one_mul] using (abs_le.mp (bound a)).2)
  have hN := WeightedTrace.le_weighted (lengthWeight_psd e (-1) (Or.inr rfl))
    baseForm (linForm ν) z (-k)
    (by
      intro a
      change (-k) * base a a ≤ lin ν a a
      rw [neg_mul]
      exact (abs_le.mp (bound a)).1)
  have scale (W : Weight) : WeightedTrace.pair W (k • baseForm) z = k * pairAt W base z z := by
    unfold WeightedTrace.pair pairAt
    simp only [LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      change W i j * (k * base (z i) (z j)) = k * (W i j * base (z i) (z j))
      ring
  rw [scale, one_mul] at hP
  change pairAt _ (lin ν) z z ≤ _ at hP
  change -k * pairAt _ base z z ≤ pairAt _ (lin ν) z z at hN
  simp only [pairAt_scale_add, one_mul] at hP
  simp only [pairAt_scale_add, neg_one_mul] at hN
  nlinarith only [hP, hN]

end Bolza.KYBall.EnergyWeights
