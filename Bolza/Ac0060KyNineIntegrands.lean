/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYFrobeniusClosedField
import Bolza.KYBall.KYNativeZEllipseDensity
import Bolza.KYBall.KYNativeZDiskUniform
import Mathlib.Tactic.Ring

/-! The field normalization row of KY, on the forward square with the factor of 96. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.Ac0060KyNineIntegrands

open Complex Set
open scoped ComplexConjugate
open KYBall.KYNativeZChart (branch disk)
open KYBall.KYNativeZEllipseDisk (branchC diskC)
open KYBall.KYNativeZEllipseDensity (densityC)
open KYBall.KYInverseSchwarzRows (lowerEuler)
open KYBall.KYFrobeniusClosedField (closedEta)
open private branch_partner from Bolza.KYBall.KYNativeZEllipseDensity

/-- The raw n2 integrand on the real forward square. -/
def n2 (C q t : ℝ) : ℝ :=
  (96 * KYBall.KYNativeZArea.density C q t) *
    (∑ i : Fin 3, ‖closedEta (disk C q t) (branch q t) i‖ ^ 2) / 3

/-- The common unsquared field factor for one analytic partner. -/
def fieldFactor (C : ℝ) (q t : ℂ) : ℂ :=
  (1 - diskC C q t * diskC C q (-t)) ^ 2 * lowerEuler (branchC q t ^ 4) ^ 4

/-- The sum of the three paired raw field squares, times the 96-copy density.
The numerator identity reduces the three terms to `2 * (1 + z*z#)^2`. -/
def n2C (C : ℝ) (q t : ℂ) : ℂ :=
  densityC C q t *
    (2 * fieldFactor C q t * fieldFactor C q (-t) *
      (1 + branchC q t * branchC q (-t)) ^ 2) / 3

private theorem real_branch_partner {q t : ℝ} :
    branchC (q : ℂ) (-(t : ℂ)) = conj (branch q t) :=
  branch_partner q t

private theorem paired_field_trace (x E z : ℂ) (J : ℝ) :
    (J : ℂ) * (2 * ((1 - x * conj x) ^ 2 * E ^ 4) *
      ((1 - conj x * x) ^ 2 * (conj E) ^ 4) * (1 + z * conj z) ^ 2) / 3 =
      ((J * (2 * ((1 - ‖x‖ ^ 2) ^ 2 * ‖E‖ ^ 4 * (1 + ‖z‖ ^ 2)) ^ 2) / 3 : ℝ) : ℂ) := by
  have hPair : E ^ 4 * (conj E) ^ 4 = (‖E‖ : ℂ) ^ 8 := by
    rw [← mul_pow, mul_conj, normSq_eq_norm_sq, Complex.ofReal_pow, ← pow_mul]
  have hx : conj x * x = (‖x‖ ^ 2 : ℝ) := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq]
  simp only [hx, mul_conj, normSq_eq_norm_sq]
  calc
    _ = (J : ℂ) * (2 * (1 - (‖x‖ : ℂ) ^ 2) ^ 4 *
        (E ^ 4 * (conj E) ^ 4) * (1 + (‖z‖ : ℂ) ^ 2) ^ 2) / 3 := by
      push_cast
      ring
    _ = _ := by rw [hPair]; push_cast; ring

/-- The reflected extension agrees with the actual Euler field on the
closed real square, including the regular value at the branch centre. -/
theorem n2C_real {C q t : ℝ} (hC : 3 ≤ C) (hq : q ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    n2C C (q : ℂ) (t : ℂ) = (n2 C q t : ℂ) := by
  have hC₀ : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 3).trans hC
  have hDisk : ‖disk C q t‖ ≤ 1 :=
    (KYBall.KYNativeZDiskUniform.disk_norm_le hC hq ht).trans (by norm_num)
  have hW := KYBall.KYNativeZShortDensity.branch_fourth_re_lt_one hq ht
  have hE :
      lowerEuler ((conj (branch q t)) ^ 4) = conj (lowerEuler (branch q t ^ 4)) := by
    rw [← map_pow]
    exact NativeChamberSchwarzPairedDensity.euler_conj _ _ _ (by norm_num) (by norm_num) _ hW
  simp only [n2C, n2, fieldFactor, neg_neg, KYBall.KYNativeZEllipseDensity.density_real hC₀ hq ht,
    KYBall.KYNativeZEllipseTrace.disk_real hC₀, KYBall.KYNativeZEllipseTrace.disk_partner hC₀ hq ht,
    KYBall.KYNativeZEllipseTrace.branch_real, real_branch_partner, hE,
    KYBall.KYFrobeniusClosedField.closedEta_norm_sum _ _ hDisk]
  exact paired_field_trace (disk C q t) (lowerEuler (branch q t ^ 4)) (branch q t)
    (96 * KYBall.KYNativeZArea.density C q t)

end Bolza.Ac0060KyNineIntegrands
