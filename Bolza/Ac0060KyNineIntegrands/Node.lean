/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060KyNineIntegrands
import Bolza.KYBall.KYNativeZNineBox

/-! The n2 projection of the boxed evaluator.
The interval expression uses `factors.fieldDensity` and the
multiplication by the rounded point 1/3. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.Ac0060KyNineIntegrands.Node

open Complex Set
open S33PsiIntervalArithmetic (Interval)
open S33PsiRoundedComplex (ComplexBox point mul square div sqrt SqrtChecked)
open KYBall.KYNativeZMassBox (argBox minusArgBox)
open KYBall.KYNativeZNineBox (factors)
open KYBall.KYNativeZDiskBox (branchBox lengthBox lengthInput onePlusLength rootInput
  diskBox diskDenInput)
open KYBall.KYNativeZGaussSeriesBox (lowerBox upperBox)
open KYBall.KYInverseSchwarzRows (lowerEuler)
open KYBall.KYNativeZChart (branch disk length)

/-- Denominator of `J0`, with the literal rounding order. -/
def density0Den (Q T C : Interval) : Interval :=
  mul (mul (mul (sqrt ((point 1).add (square T))) (lengthBox Q T)) (onePlusLength Q T))
    (mul C (sqrt (minusArgBox (argBox Q T)).normSq))

/-- The third row of `valueRows` at `factors Q T C`. -/
def n2Box (Q T C : Interval) : Interval :=
  mul (factors Q T C).fieldDensity (point (1 / 3))

private theorem point_one : (point 1).Contains (1 : ℝ) := by
  simpa only [Rat.cast_one] using S33PsiRoundedComplex.contains_point 1

private theorem minus_arg_contains {W : ComplexBox} {w : ℂ} (hw : W.Contains w) :
    (minusArgBox W).Contains (1 - w) := by
  refine ⟨?_, ?_⟩
  · simpa only [minusArgBox, sub_eq_add_neg, add_re, neg_re, one_re] using
      Interval.contains_add point_one (Interval.contains_neg hw.1)
  · simpa only [minusArgBox, sub_im, one_im, zero_sub] using Interval.contains_neg hw.2

private theorem density0_contains {Q T C : Interval} {q t c : ℝ}
    (hq : Q.Contains q) (ht : T.Contains t) (hc : C.Contains c)
    (hW : (argBox Q T).Contains (branch q t ^ 4))
    (hLen : SqrtChecked (lengthInput Q T))
    (hT : SqrtChecked ((point 1).add (square T)))
    (hWcut : SqrtChecked (minusArgBox (argBox Q T)).normSq)
    (hDen : 0 < (density0Den Q T C).lo) :
    let D := Real.sqrt (1 + t ^ 2) * length q t * (1 + length q t) *
      (c * ‖1 - branch q t ^ 4‖)
    (div (mul (point 192) Q) (density0Den Q T C)).Contains (192 * q / D) ∧ 0 < D := by
  have hLength := KYBall.KYNativeZDiskBox.length_contains hq ht hLen
  have hRootT := S33PsiRoundedComplex.contains_sqrt
    (Interval.contains_add point_one (S33PsiRoundedComplex.contains_square ht)) hT
  have hRootW := S33PsiRoundedComplex.contains_sqrt
    (ComplexBox.contains_normSq (minus_arg_contains hW)) hWcut
  rw [normSq_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at hRootW
  have hD : (density0Den Q T C).Contains
      (Real.sqrt (1 + t ^ 2) * length q t * (1 + length q t) *
        (c * ‖1 - branch q t ^ 4‖)) :=
    S33PsiRoundedComplex.contains_mul
      (S33PsiRoundedComplex.contains_mul (S33PsiRoundedComplex.contains_mul hRootT hLength)
        (Interval.contains_add point_one hLength))
      (S33PsiRoundedComplex.contains_mul hc hRootW)
  have hNum : (mul (point 192) Q).Contains (192 * q) := by
    simpa only [Rat.cast_ofNat] using
      S33PsiRoundedComplex.contains_mul (S33PsiRoundedComplex.contains_point 192) hq
  exact ⟨S33PsiRoundedComplex.contains_div hNum hD hDen,
    (by exact_mod_cast hDen : (0 : ℝ) < ((density0Den Q T C).lo : ℝ)).trans_le hD.1⟩

private theorem cancel_field_factor (q D H r s : ℝ) (hD : D ≠ 0) (hH : H ≠ 0) (hr : r ≠ 0) :
    (96 * (2 * q / (D * H * r))) * (2 * (r * H * s) ^ 2) / 3 =
      (2 * (192 * q / D)) * (r * H * s ^ 2) * (1 / 3) := by
  field_simp [hD, hH, hr] <;> ring

/-- The single-box enclosure of the real n2 integrand. Only the disk,
series, and density denominator guards are needed for this row. -/
theorem n2_box_contains {Q T C : Interval} {q t c : ℝ}
    (hq : Q.Contains q) (ht : T.Contains t) (hc : C.Contains c)
    (hq01 : q ∈ Icc (0 : ℝ) 1) (ht01 : t ∈ Icc (0 : ℝ) 1)
    (hLen : SqrtChecked (lengthInput Q T)) (hLpos : 0 < (onePlusLength Q T).lo)
    (hRoot : (rootInput T).RootChecked)
    (hCD : SqrtChecked (diskDenInput Q T C)) (hCDpos : 0 < (sqrt (diskDenInput Q T C)).lo)
    (hHpos : 0 < (lowerBox (argBox Q T)).normSq.lo)
    (hX : (diskBox Q T C (lowerBox (argBox Q T)) (upperBox (argBox Q T))).normSq.hi < 1)
    (hT : SqrtChecked ((point 1).add (square T)))
    (hWcut : SqrtChecked (minusArgBox (argBox Q T)).normSq)
    (hDen : 0 < (density0Den Q T C).lo) :
    (n2Box Q T C).Contains (n2 c q t) := by
  have hBranch := KYBall.KYNativeZDiskBox.branch_contains hq ht hLen hLpos
  have hW : (argBox Q T).Contains (branch q t ^ 4) := by
    simpa only [argBox, ← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num] using
      ComplexBox.contains_square (ComplexBox.contains_square hBranch)
  have hRad := KYBall.KYNativeZGaussGeometry.argument_norm_le hq01 ht01
  have hLower := KYBall.KYNativeZGaussSeriesBox.lower_contains hW hRad
  have hUpper := KYBall.KYNativeZGaussSeriesBox.upper_contains hW hRad
  have hDisk := KYBall.KYNativeZDiskBox.disk_contains hq ht hc hLower hUpper
    hLen hRoot hCD hCDpos hHpos
  have hDiskNorm := ComplexBox.contains_normSq hDisk
  have hEulerNorm := ComplexBox.contains_normSq hLower
  rw [normSq_eq_norm_sq] at hDiskNorm hEulerNorm
  have hx : ‖disk c q t‖ ^ 2 < 1 := hDiskNorm.2.trans_lt (by exact_mod_cast hX)
  have hDiskUnit : ‖disk c q t‖ ≤ 1 :=
    (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hx.le)
  have hH : 0 < ‖lowerEuler (branch q t ^ 4)‖ ^ 2 :=
    (by exact_mod_cast hHpos : (0 : ℝ) < ((lowerBox (argBox Q T)).normSq.lo : ℝ)).trans_le
      hEulerNorm.1
  have hH4 : ‖lowerEuler (branch q t ^ 4)‖ ^ 4 ≠ 0 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact pow_ne_zero _ hH.ne'
  have hr : (1 - ‖disk c q t‖ ^ 2) ^ 2 ≠ 0 := pow_ne_zero _ (sub_pos.mpr hx).ne'
  have hR := S33PsiRoundedComplex.contains_square
    (Interval.contains_add point_one (Interval.contains_neg hDiskNorm))
  have hHfour := S33PsiRoundedComplex.contains_square hEulerNorm
  rw [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num] at hHfour
  have hB := S33PsiRoundedComplex.contains_square
    (Interval.contains_add point_one (ComplexBox.contains_normSq hBranch))
  rw [normSq_eq_norm_sq] at hB
  obtain ⟨hJ0, hDpos⟩ := density0_contains hq ht hc hW hLen hT hWcut hDen
  have hTwo : (point 2).Contains (2 : ℝ) := by
    simpa only [Rat.cast_ofNat] using S33PsiRoundedComplex.contains_point 2
  have hThird : (point (1 / 3)).Contains (1 / 3 : ℝ) := by
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using
      S33PsiRoundedComplex.contains_point (1 / 3)
  have hOut := S33PsiRoundedComplex.contains_mul
    (S33PsiRoundedComplex.contains_mul (S33PsiRoundedComplex.contains_mul hTwo hJ0)
      (S33PsiRoundedComplex.contains_mul (S33PsiRoundedComplex.contains_mul hR hHfour) hB)) hThird
  unfold n2
  rw [KYBall.KYFrobeniusClosedField.closedEta_norm_sum _ _ hDiskUnit, KYBall.KYNativeZArea.density]
  rw [show Real.sqrt (1 + t ^ 2) * length q t * (1 + length q t) *
        (c * ‖1 - branch q t ^ 4‖ * ‖lowerEuler (branch q t ^ 4)‖ ^ 4 *
          (1 - ‖disk c q t‖ ^ 2) ^ 2) =
      (Real.sqrt (1 + t ^ 2) * length q t * (1 + length q t) *
        (c * ‖1 - branch q t ^ 4‖)) * ‖lowerEuler (branch q t ^ 4)‖ ^ 4 *
          (1 - ‖disk c q t‖ ^ 2) ^ 2 by simp only [mul_assoc]]
  rw [cancel_field_factor _ _ _ _ _ hDpos.ne' hH4 hr]
  simpa only [n2Box, factors, KYBall.KYNativeZNineBox.sub, density0Den, sub_eq_add_neg] using hOut

end Bolza.Ac0060KyNineIntegrands.Node
