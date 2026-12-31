/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYInverseSchwarzRows
import Bolza.KYBall.NativeTrialBranchSeed

/-! Use the two ordered sphere ratios as coordinates on the native trial chamber. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZChart

open Complex Set
open ThinPartCoordinateChambers (V chamber radiusSq)
open KYInverseSchwarzRows (lowerEuler upperEuler squareInverse)

def length (q t : ℝ) : ℝ := Real.sqrt (1 + q ^ 4 * (1 + t ^ 2))

private theorem length_pos (q t : ℝ) : 0 < length q t :=
  Real.sqrt_pos.mpr (by positivity)

private theorem length_sq (q t : ℝ) : length q t ^ 2 = 1 + q ^ 4 * (1 + t ^ 2) :=
  Real.sq_sqrt (by positivity)

/-- The native fold orders the coordinates as Z, X, Y. -/
def spherePoint (q t : ℝ) : V :=
  ![1 / length q t, q ^ 2 / length q t, q ^ 2 * t / length q t]

/-- The finite branch coordinate of the normalized sphere point. -/
def branch (q t : ℝ) : ℂ :=
  NativeTrialBranchSeed.branchCoordinate (spherePoint q t)

theorem branch_eq (q t : ℝ) :
    branch q t = ((q ^ 2 / (1 + length q t) : ℝ) : ℂ) * (1 + I * (t : ℂ)) := by
  have hN := (length_pos q t).ne'
  have hN₁ : 1 + length q t ≠ 0 := by linarith [length_pos q t]
  have cancel (v : ℝ) : v / length q t / (1 + 1 / length q t) =
      v / (1 + length q t) := by
    rw [show 1 + 1 / length q t = (1 + length q t) / length q t by
      field_simp [hN] <;> ring, div_div_eq_mul_div]
    field_simp [hN, hN₁]
  apply Complex.ext
  · change (q ^ 2 / length q t) / (1 + 1 / length q t) = _
    simpa only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, one_re,
      zero_mul, mul_zero, sub_zero, add_zero, mul_one] using cancel (q ^ 2)
  · change (q ^ 2 * t / length q t) / (1 + 1 / length q t) = _
    simp only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, one_im,
      zero_mul, mul_zero, one_mul, add_zero, zero_add, mul_re]
    rw [cancel, div_mul_eq_mul_div]

/-- Every point in the open ordered unit chamber has the two square
parameters used by the proposed integration rule. -/
theorem exists_square_parameters {x : V} (hx : x ∈ chamber) (hUnit : radiusSq x = 1) :
    ∃ q ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) 1, spherePoint q t = x := by
  let q := Real.sqrt (x 1 / x 0)
  let t := x 2 / x 1
  have h0 : 0 < x 0 := hx.1 0
  have h1 : 0 < x 1 := hx.1 1
  have h2 : 0 < x 2 := hx.1 2
  have h10 : x 1 < x 0 := hx.2 (by decide : (0 : Fin 3) < 1)
  have h21 : x 2 < x 1 := hx.2 (by decide : (1 : Fin 3) < 2)
  have hq : 0 < q := Real.sqrt_pos.mpr (div_pos h1 h0)
  have hq₂ : q ^ 2 = x 1 / x 0 := Real.sq_sqrt (div_nonneg h1.le h0.le)
  have ht : 0 < t := div_pos h2 h1
  have ht₁ : t < 1 := (div_lt_one h1).mpr h21
  have hq₁ : q < 1 := (sq_lt_sq₀ hq.le zero_le_one).mp (by
    rw [hq₂, one_pow]
    exact (div_lt_one h0).mpr h10)
  have hqt : q ^ 2 * t = x 2 / x 0 := by
    rw [hq₂]
    unfold t
    field_simp [h0.ne', h1.ne'] <;> ring
  have hsum : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    simpa only [radiusSq, Fin.sum_univ_three, add_assoc] using hUnit
  have hN : length q t = (x 0)⁻¹ := by
    apply (sq_eq_sq₀ (length_pos q t).le (inv_nonneg.mpr h0.le)).mp
    rw [length_sq, show q ^ 4 * (1 + t ^ 2) = (q ^ 2) ^ 2 + (q ^ 2 * t) ^ 2 by ring,
      hqt, hq₂]
    field_simp [h0.ne'] <;> linarith only [hsum]
  refine ⟨q, ⟨hq, hq₁⟩, t, ⟨ht, ht₁⟩, ?_⟩
  funext i
  fin_cases i
  · change 1 / length q t = x 0
    rw [hN, div_inv_eq_mul, one_mul]
  · change (q ^ 2) / length q t = x 1
    rw [hq₂, hN, div_inv_eq_mul, div_mul_cancel₀ _ h0.ne']
  · change (q ^ 2 * t) / length q t = x 2
    rw [hqt, hN, div_inv_eq_mul, div_mul_cancel₀ _ h0.ne']

/-- The explicit forward disk value has the squared inverse law. The
identification of its phase with the marked developing chart is separate. -/
def disk (C q t : ℝ) : ℂ :=
  ((q : ℂ) * (1 + I * (t : ℂ)) ^ (2⁻¹ : ℂ)) /
    (Real.sqrt (C * (1 + length q t)) : ℂ) *
    (upperEuler (branch q t ^ 4) / lowerEuler (branch q t ^ 4))

theorem disk_sq (C q t : ℝ) (hC : 0 < C) :
    disk C q t ^ 2 = squareInverse C (branch q t) := by
  have hN : 0 < 1 + length q t := by linarith [length_pos q t]
  have hr : ((1 + I * (t : ℂ)) ^ (2⁻¹ : ℂ)) ^ 2 = 1 + I * (t : ℂ) :=
    Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)
  have hs : (Real.sqrt (C * (1 + length q t)) : ℂ) ^ 2 =
      ((C * (1 + length q t) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hC.le hN.le)]
  unfold disk squareInverse
  rw [mul_pow, div_pow, mul_pow, hr, hs]
  congr 1
  rw [branch_eq]
  push_cast
  have hC' : (C : ℂ) ≠ 0 := ofReal_ne_zero.mpr hC.ne'
  have hN' : ((1 + length q t : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hN.ne'
  push_cast at hN'
  field_simp [hC', hN'] <;> ring

end Bolza.KYBall.KYNativeZChart

#print axioms Bolza.KYBall.KYNativeZChart.branch_eq
#print axioms Bolza.KYBall.KYNativeZChart.exists_square_parameters
#print axioms Bolza.KYBall.KYNativeZChart.disk_sq
