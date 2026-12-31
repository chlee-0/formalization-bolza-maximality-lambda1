/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYChamberBeltramiCap
import Bolza.KYBall.KYInverseSchwarzRows
import Bolza.NativeChamberSchwarzVertexRows
import Bolza.NativeChamberSchwarzEulerNonzero
import Batteries.Tactic.OpenPrivate

/-! Geometric tail bounds for the two literal KY Euler integrals. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYChamberEulerBounds

open Complex KYInverseSchwarzRows
open ThinPartVertexEulerIntegral (euler)
open private euler_eq_series_bounded from Bolza.NativeChamberSchwarzVertexRows

private theorem coeff_succ_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : a < c) (hb₁ : b ≤ 1) (n : ℕ) :
    ordinaryHypergeometricCoefficient a b c (n + 1) ≤
      ordinaryHypergeometricCoefficient a b c n := by
  have hc := ha.trans hac
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hcn : 0 < (n : ℝ) + c := by positivity
  have hP := (ascPochhammer_pos n c hc).ne'
  have hf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hRec : ordinaryHypergeometricCoefficient a b c (n + 1) =
      ordinaryHypergeometricCoefficient a b c n *
        (((n : ℝ) + a) * ((n : ℝ) + b) / (((n : ℝ) + c) * ((n : ℝ) + 1))) := by
    simp only [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval, Nat.factorial_succ]
    push_cast
    field_simp [hf, hP, hn.ne', hcn.ne'] <;> ring
  rw [hRec]
  have hRatio : ((n : ℝ) + a) * ((n : ℝ) + b) / (((n : ℝ) + c) * ((n : ℝ) + 1)) ≤ 1 :=
    (div_le_one (mul_pos hcn hn)).mpr
      (mul_le_mul (add_le_add_right hac.le _) (add_le_add_right hb₁ _) (by positivity) hcn.le)
  exact mul_le_of_le_one_right
    (ThinPartVertexDenominator.coefficient_bounds a b c ha hb hc hac.le hb₁ n).1 hRatio

private theorem euler_sub_one_le {a b c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hac : a < c) (hbc : b < c) (hb₁ : b ≤ 1) (w : ℂ) (hw : ‖w‖ < 1) :
    ‖euler a b c w - 1‖ ≤ ordinaryHypergeometricCoefficient a b c 1 * ‖w‖ / (1 - ‖w‖) := by
  let coeff := ordinaryHypergeometricCoefficient a b c
  let term := fun n : ℕ => (coeff n : ℂ) * w ^ n
  have hc := ha.trans hac
  have hGeom : Summable (fun n : ℕ => ‖w‖ ^ n) :=
    summable_geometric_of_abs_lt_one (by rw [abs_of_nonneg (norm_nonneg w)]; exact hw)
  have hNorm : ∀ n, ‖term n‖ = coeff n * ‖w‖ ^ n := by
    intro n
    simp only [term, norm_mul, norm_pow, norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (ThinPartVertexDenominator.coefficient_bounds a b c ha hb hc hac.le hb₁ n).1]
  have hSummable : Summable term := hGeom.of_norm_bounded (fun n => by
    rw [hNorm]
    exact mul_le_of_le_one_left (pow_nonneg (norm_nonneg w) n)
      (ThinPartVertexDenominator.coefficient_bounds a b c ha hb hc hac.le hb₁ n).2)
  have hSum : HasSum term (euler a b c w) := by
    rw [euler_eq_series_bounded a b c ha hb hac hbc hb₁ w hw]
    exact hSummable.hasSum
  have hTail := (hasSum_nat_add_iff' 1).2 hSum
  have h0 : term 0 = 1 := by simp [term, coeff, ordinaryHypergeometricCoefficient]
  rw [Finset.sum_range_one, h0] at hTail
  have hCoeff : ∀ n : ℕ, coeff (n + 1) ≤ coeff 1 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (coeff_succ_le ha hb hac hb₁ (n + 1)).trans ih
  have hBound : ∀ n : ℕ, ‖term (n + 1)‖ ≤ coeff 1 * ‖w‖ * ‖w‖ ^ n := by
    intro n
    calc
      _ = (coeff (n + 1) * ‖w‖) * ‖w‖ ^ n := by rw [hNorm, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hCoeff n) (norm_nonneg w)) (pow_nonneg (norm_nonneg w) n)
  have h := norm_sub_le_of_geometric_bound_of_hasSum hw hBound hTail 0
  simpa only [Finset.range_zero, Finset.sum_empty, zero_sub, norm_neg, pow_zero, mul_one] using h

/-- Absolute bounds for the lower and upper literal rows, in the
normalization that has constant coefficient one. -/
theorem row_norms (w : ℂ) (hw : ‖w‖ < 1) :
    ‖lowerEuler w‖ ≤ 1 + ‖w‖ / (28 * (1 - ‖w‖)) ∧
    1 - ‖w‖ / (12 * (1 - ‖w‖)) ≤ ‖upperEuler w‖ := by
  have hLow := euler_sub_one_le (a := 1 / 8) (b := 1 / 4) (c := 7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w hw
  have hUp := euler_sub_one_le (a := 1 / 4) (b := 3 / 8) (c := 9 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) w hw
  have hL : (ordinaryHypergeometricCoefficient (1 / 8) (1 / 4) (7 / 8) 1 : ℝ) = 1 / 28 := by
    norm_num [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval]
  have hU : (ordinaryHypergeometricCoefficient (1 / 4) (3 / 8) (9 / 8) 1 : ℝ) = 1 / 12 := by
    norm_num [ordinaryHypergeometricCoefficient, ascPochhammer_succ_eval]
  have e28 : (1 / 28 : ℝ) * ‖w‖ / (1 - ‖w‖) = ‖w‖ / (28 * (1 - ‖w‖)) := by
    field_simp [sub_ne_zero.mpr (ne_of_gt hw)] <;> ring
  have e12 : (1 / 12 : ℝ) * ‖w‖ / (1 - ‖w‖) = ‖w‖ / (12 * (1 - ‖w‖)) := by
    field_simp [sub_ne_zero.mpr (ne_of_gt hw)] <;> ring
  rw [hL, e28] at hLow
  rw [hU, e12] at hUp
  have hx := norm_sub_norm_le (lowerEuler w) (1 : ℂ)
  have hy := norm_sub_norm_le (1 : ℂ) (upperEuler w)
  rw [norm_one] at hx
  rw [norm_one, norm_sub_rev] at hy
  change ‖lowerEuler w - 1‖ ≤ _ at hLow
  change ‖upperEuler w - 1‖ ≤ _ at hUp
  constructor <;> linarith

/-- On the chamber the row estimates and the literal squared inverse
identity supply both analytic inputs to the scalar cap. -/
theorem analytic_inputs {C : ℝ} {z ζ : ℂ}
    (hr : ‖z‖ ^ 2 ≤ 2 - Real.sqrt 3) (hC : 0 < C) (hC₂ : C ^ 2 ≤ 9.9)
    (he : ζ ^ 2 = squareInverse C z) :
    0.312 * ‖z‖ ≤ ‖ζ‖ ^ 2 ∧ ‖lowerEuler (z ^ 4)‖ ^ 4 ≤ 1 + 0.155 * ‖z‖ ^ 4 := by
  have ht : ‖z‖ ^ 2 ≤ 0.5 := by
    have hroot : (1.5 : ℝ) ≤ Real.sqrt 3 :=
      (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
        (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    linarith only [hr, hroot]
  have hw : ‖z ^ 4‖ < 1 := by
    rw [norm_pow]
    have h := pow_le_pow_left₀ (sq_nonneg ‖z‖) ht 2
    rw [← pow_mul] at h
    exact h.trans_lt (by norm_num)
  have hRows := row_norms (z ^ 4) hw
  have hRe : (z ^ 4).re < 1 := (Complex.re_le_norm _).trans_lt hw
  have hpos : 0 < ‖lowerEuler (z ^ 4)‖ := by
    apply norm_pos_iff.mpr
    have hp := NativeChamberSchwarzEulerNonzero.euler_re_pos
      (1 / 8) (1 / 4) (7 / 8) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (z ^ 4) hRe
    intro h
    change 0 < (lowerEuler (z ^ 4)).re at hp
    simpa [h] using hp
  have hx := congrArg norm he
  simp only [norm_pow, squareInverse, norm_mul, norm_div, norm_real, Real.norm_eq_abs,
    abs_of_pos hC] at hx
  rw [div_mul_eq_mul_div] at hx
  rw [norm_pow] at hRows
  exact KYChamberBeltramiCap.bounds_of_row_norms (norm_nonneg z) hr hpos
    hRows.1 hRows.2 hC hC₂ hx

end Bolza.KYBall.KYChamberEulerBounds

#print axioms Bolza.KYBall.KYChamberEulerBounds.row_norms
#print axioms Bolza.KYBall.KYChamberEulerBounds.analytic_inputs
