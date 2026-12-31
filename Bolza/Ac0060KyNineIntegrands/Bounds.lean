/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060KyNineIntegrands
import Bolza.KYBall.KYNativeZComplexEulerTail
import Bolza.KYBall.KYNativeZSliceArithmetic

/-! Read only the n2 entry of the retained rational slice sheet. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.Ac0060KyNineIntegrands.Bounds

open Complex Polynomial
open KYBall.KYNativeZEllipseDisk (branchC diskC)
open KYBall.KYNativeZEllipseDensity (densityC)
open KYBall.KYInverseSchwarzRows (lowerEuler)
open KYBall.KYNativeZFrontierJetCheck (Limits)
open KYBall.KYNativeZSliceArithmetic (Sheet checks merge products tableXY tableZ)

/-- The first omitted coefficient of the lower Euler row is 1/28.
This is the Euler estimate used in the field-factor column. -/
theorem lower_norm_le {w : ℂ} {r : ℝ} (hw : ‖w‖ ≤ r) (hr : r < 1) :
    ‖lowerEuler w‖ ≤ 1 + r / (28 * (1 - r)) := by
  have h := KYBall.KYNativeZComplexEulerTail.remainder_le
    (a := 1 / 8) (b := 1 / 4) (c := 7 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1 hw hr
  have hZero : ordinaryHypergeometricCoefficient (1 / 8 : ℝ) (1 / 4) (7 / 8) 0 = 1 := by
    simp [ordinaryHypergeometricCoefficient]
  have hOne := (KYBall.KYNativeZSeriesCoefficients.lower_eq (1 : Fin 8)).symm
  norm_num [KYBall.KYNativeZSeriesCoefficients.lower] at hOne
  simp only [Finset.sum_range_one, pow_zero, mul_one] at h
  rw [hZero, Complex.ofReal_one, hOne, pow_one] at h
  have hRemainder : ‖lowerEuler w - 1‖ ≤ r / (28 * (1 - r)) := by
    have he : (1 / 28 : ℝ) * r / (1 - r) = r / (28 * (1 - r)) := by
      simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
      ring
    simpa only [lowerEuler, he] using h
  calc
    ‖lowerEuler w‖ = ‖(lowerEuler w - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ ‖lowerEuler w - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_one, add_comm (1 : ℝ)]
      exact add_le_add hRemainder le_rfl

/-- These comparisons are already in the 140 checked inequalities of the
retained sheet. Reading out n2 only uses its field entries and row 2. -/
theorem checked_field_budget {L : Limits} {S : Sheet} {M : Fin 9 → ℚ}
    (h : (checks tableXY tableZ L S M).all id = true) :
    let H := merge L
    H.argument ≤ S.field.branch ^ 4 ∧
    (1 + H.product) ^ 2 * (1 + H.argument / (28 * (1 - H.argument))) ^ 4 ≤ S.field.scalar ∧
    S.field.scalar * (1 + S.field.branch ^ 2) ≤ S.field.xy ∧
    2 * S.field.scalar * S.field.branch ≤ S.field.z ∧
    products H.density S 2 ≤ M 2 := by
  dsimp only
  have read {P : Prop} [Decidable P]
      (hp : decide P ∈ checks tableXY tableZ L S M) : P :=
    of_decide_eq_true (List.all_eq_true.mp h _ hp)
  refine ⟨read ?_, read ?_, read ?_, read ?_, read ?_⟩
  · simp only [checks, List.mem_append, List.mem_cons, eq_self, true_or, or_true]
  · simp only [checks, List.mem_append, List.mem_cons, eq_self, true_or, or_true]
  · simp only [checks, List.mem_append, List.mem_cons, eq_self, true_or, or_true]
  · simp only [checks, List.mem_append, List.mem_cons, eq_self, true_or, or_true]
  · simp only [checks, List.mem_append]
    right
    right
    right
    exact List.mem_cons_self

private theorem pair_bound {a b : ℂ} {K : ℝ} (ha : ‖a‖ ≤ K) (hb : ‖b‖ ≤ K) :
    ‖1 + a * b‖ ≤ 1 + K ^ 2 := by
  calc
    ‖1 + a * b‖ ≤ ‖(1 : ℂ)‖ + ‖a * b‖ := norm_add_le _ _
    _ ≤ 1 + K ^ 2 := by
      rw [norm_one, norm_mul, sq]
      exact add_le_add le_rfl (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg a).trans ha))

private theorem field_norm_le {C : ℝ} {q t : ℂ} {X r : ℝ}
    (hX : ‖diskC C q t * diskC C q (-t)‖ ≤ X)
    (hW : ‖branchC q t ^ 4‖ ≤ r) (hr : r < 1) :
    ‖fieldFactor C q t‖ ≤ (1 + X) ^ 2 * (1 + r / (28 * (1 - r))) ^ 4 := by
  have hComplement : ‖1 - diskC C q t * diskC C q (-t)‖ ≤ 1 + X := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖diskC C q t * diskC C q (-t)‖ := norm_sub_le _ _
      _ ≤ _ := by rw [norm_one]; exact add_le_add le_rfl hX
  simpa only [fieldFactor, norm_mul, norm_pow] using
    (mul_le_mul
      (pow_le_pow_left₀ (norm_nonneg _) hComplement 2)
      (pow_le_pow_left₀ (norm_nonneg _) (lower_norm_le hW hr) 4)
      (pow_nonneg (norm_nonneg _) 4)
      (sq_nonneg (1 + X)))

/-- Field density bound at the precision of the sheet, before rounding to
the individual row's frontier budget. -/
theorem n2C_sheet_le {C : ℝ} {q t : ℂ} {L : Limits} {S : Sheet} {M : Fin 9 → ℚ}
    (hChecks : (checks tableXY tableZ L S M).all id = true)
    (hb : 0 ≤ S.field.branch) (hr : (merge L).argument < 1)
    (hD : ‖densityC C q t‖ ≤ ((merge L).density : ℝ))
    (hX : ‖diskC C q t * diskC C q (-t)‖ ≤ ((merge L).product : ℝ))
    (hW : ‖branchC q t ^ 4‖ ≤ ((merge L).argument : ℝ))
    (hWs : ‖branchC q (-t) ^ 4‖ ≤ ((merge L).argument : ℝ)) :
    ‖n2C C q t‖ ≤ ((merge L).density : ℝ) *
      (2 * (S.field.xy : ℝ) ^ 2 + (S.field.z : ℝ) ^ 2) / 3 := by
  obtain ⟨hBranch, hScalar, hXY, _, _⟩ := checked_field_budget hChecks
  have hb' : 0 ≤ (S.field.branch : ℝ) := by exact_mod_cast hb
  have hr' : ((merge L).argument : ℝ) < 1 := by exact_mod_cast hr
  have hBranch' : ((merge L).argument : ℝ) ≤ (S.field.branch : ℝ) ^ 4 := by exact_mod_cast hBranch
  have hBranchNorm {z : ℂ} (hz : ‖z ^ 4‖ ≤ ((merge L).argument : ℝ)) :
      ‖z‖ ≤ (S.field.branch : ℝ) := by
    rw [norm_pow] at hz
    by_contra! ht
    exact (not_lt_of_ge (hz.trans hBranch')) (pow_lt_pow_left₀ ht hb' (by norm_num))
  have hScalar' : (1 + ((merge L).product : ℝ)) ^ 2 *
      (1 + ((merge L).argument : ℝ) / (28 * (1 - ((merge L).argument : ℝ)))) ^ 4 ≤
        (S.field.scalar : ℝ) := by exact_mod_cast hScalar
  have hXY' : (S.field.scalar : ℝ) * (1 + (S.field.branch : ℝ) ^ 2) ≤
      (S.field.xy : ℝ) := by exact_mod_cast hXY
  have hF := (field_norm_le hX hW hr').trans hScalar'
  have hXs : ‖diskC C q (-t) * diskC C q (-(-t))‖ ≤ ((merge L).product : ℝ) := by
    simpa only [neg_neg, mul_comm] using hX
  have hFs := (field_norm_le hXs hWs hr').trans hScalar'
  have hN := pair_bound (hBranchNorm hW) (hBranchNorm hWs)
  have hp : ‖fieldFactor C q t‖ * ‖1 + branchC q t * branchC q (-t)‖ ≤ (S.field.xy : ℝ) :=
    (mul_le_mul hF hN (norm_nonneg _) ((norm_nonneg _).trans hF)).trans hXY'
  have hps : ‖fieldFactor C q (-t)‖ * ‖1 + branchC q t * branchC q (-t)‖ ≤ (S.field.xy : ℝ) :=
    (mul_le_mul hFs hN (norm_nonneg _) ((norm_nonneg _).trans hFs)).trans hXY'
  have hpPair :
      (‖fieldFactor C q t‖ * ‖1 + branchC q t * branchC q (-t)‖) *
        (‖fieldFactor C q (-t)‖ * ‖1 + branchC q t * branchC q (-t)‖) ≤
        (S.field.xy : ℝ) ^ 2 := by
    rw [sq]
    exact mul_le_mul hp hps (by positivity) ((by positivity : 0 ≤
      ‖fieldFactor C q t‖ * ‖1 + branchC q t * branchC q (-t)‖).trans hp)
  have hPosD := (norm_nonneg _).trans hD
  calc
    ‖n2C C q t‖ = ‖densityC C q t‖ *
        (2 * ((‖fieldFactor C q t‖ * ‖1 + branchC q t * branchC q (-t)‖) *
          (‖fieldFactor C q (-t)‖ * ‖1 + branchC q t * branchC q (-t)‖))) / 3 := by
      simp only [n2C, norm_div, norm_mul, norm_pow, norm_ofNat]
      ring
    _ ≤ ((merge L).density : ℝ) * (2 * (S.field.xy : ℝ) ^ 2) / 3 :=
      div_le_div_of_nonneg_right
        (mul_le_mul hD (mul_le_mul_of_nonneg_left hpPair (by norm_num)) (by positivity) hPosD)
        (by norm_num)
    _ ≤ _ := (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg (S.field.z : ℝ))) hPosD)
      (by norm_num))

/-- Pointwise n2 bound from the actual quantities read from a frontier cell.
The compact numerator identity needs only the two xy contributions on
the right of the bound. The z contribution is nonnegative. -/
theorem n2C_bound {C : ℝ} {q t : ℂ} {L : Limits} {S : Sheet} {M : Fin 9 → ℚ}
    (hChecks : (checks tableXY tableZ L S M).all id = true)
    (hb : 0 ≤ S.field.branch) (hr : (merge L).argument < 1)
    (hD : ‖densityC C q t‖ ≤ ((merge L).density : ℝ))
    (hX : ‖diskC C q t * diskC C q (-t)‖ ≤ ((merge L).product : ℝ))
    (hW : ‖branchC q t ^ 4‖ ≤ ((merge L).argument : ℝ))
    (hWs : ‖branchC q (-t) ^ 4‖ ≤ ((merge L).argument : ℝ)) :
    ‖n2C C q t‖ ≤ (M 2 : ℝ) := by
  obtain ⟨_, _, _, _, hBudget⟩ := checked_field_budget hChecks
  have hRow : (((merge L).density : ℝ) * (2 * (S.field.xy : ℝ) ^ 2 + (S.field.z : ℝ) ^ 2)) / 3
      ≤ (M 2 : ℝ) := by
    change (merge L).density * (2 * S.field.xy ^ 2 + S.field.z ^ 2) / 3 ≤ M 2 at hBudget
    exact_mod_cast hBudget
  exact (n2C_sheet_le hChecks hb hr hD hX hW hWs).trans hRow

end Bolza.Ac0060KyNineIntegrands.Bounds

#print axioms Bolza.Ac0060KyNineIntegrands.Bounds.n2C_sheet_le
