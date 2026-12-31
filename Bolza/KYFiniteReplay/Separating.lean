/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Separating

/-- Shrinking the half-length can only increase the normalized twist factor
when the twist ratio is in the first half of a full turn. -/
theorem cosh_mul_le {A a v : ℝ} (hA : 0 ≤ A) (hAa : A ≤ a)
    (hv : 0 ≤ v) (hvHalf : v ≤ 1 / 2) :
    Real.cosh (a * v) * Real.cosh (A / 2) ≤
      Real.cosh (A * v) * Real.cosh (a / 2) := by
  have ha : 0 ≤ a := hA.trans hAa
  have hp : 0 ≤ a / 2 + A * v := by positivity
  have hm : 0 ≤ a / 2 - A * v := by
    have h := mul_le_mul_of_nonneg_left hvHalf hA
    linarith
  have hPlus : Real.cosh (a * v + A / 2) ≤ Real.cosh (a / 2 + A * v) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (by positivity : 0 ≤ a * v + A / 2), abs_of_nonneg hp]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hAa) (sub_nonneg.mpr hvHalf)]
  have hMinus : Real.cosh (a * v - A / 2) ≤ Real.cosh (a / 2 - A * v) := by
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg hm, abs_le]
    constructor
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hAa) (by positivity : 0 ≤ 1 / 2 + v)]
    · nlinarith only [mul_nonneg (by positivity : 0 ≤ a + A) (sub_nonneg.mpr hvHalf)]
  rw [Real.cosh_add, Real.cosh_add] at hPlus
  rw [Real.cosh_sub, Real.cosh_sub] at hMinus
  linarith only [hPlus, hMinus, show Real.cosh (a / 2) * Real.cosh (A * v) =
    Real.cosh (A * v) * Real.cosh (a / 2) from mul_comm _ _]

/-- The common one-variable part of the separating-curve bound attains
its maximum at an endpoint. -/
theorem endpoint_max {k m c M : ℝ} (hm : 1 < m) (hmc : m ≤ c) (hcM : c ≤ M) :
    c + k / (c - 1) ≤ max (m + k / (m - 1)) (M + k / (M - 1)) := by
  have hm' : 0 < m - 1 := sub_pos.mpr hm
  have hc' : 0 < c - 1 := sub_pos.mpr (hm.trans_le hmc)
  have hM' : 0 < M - 1 := sub_pos.mpr ((hm.trans_le hmc).trans_le hcM)
  by_cases hk : (c - 1) * (m - 1) ≤ k
  · apply le_trans _ (le_max_left _ _)
    have h : 1 ≤ k / ((c - 1) * (m - 1)) :=
      (le_div_iff₀ (mul_pos hc' hm')).mpr (by simpa using hk)
    have hDiff : m + k / (m - 1) - (c + k / (c - 1)) =
        (c - m) * (k / ((c - 1) * (m - 1)) - 1) := by
      field_simp [hm'.ne', hc'.ne'] <;> ring
    apply sub_nonneg.mp
    rw [hDiff]
    exact mul_nonneg (sub_nonneg.mpr hmc) (sub_nonneg.mpr h)
  · apply le_trans _ (le_max_right _ _)
    have hk' : k ≤ (c - 1) * (M - 1) := (le_of_not_ge hk).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (hmc.trans hcM) 1) hc'.le)
    have h : k / ((c - 1) * (M - 1)) ≤ 1 :=
      (div_le_iff₀ (mul_pos hc' hM')).mpr (by simpa using hk')
    have hDiff : M + k / (M - 1) - (c + k / (c - 1)) =
        (M - c) * (1 - k / ((c - 1) * (M - 1))) := by
      field_simp [hM'.ne', hc'.ne'] <;> ring
    apply sub_nonneg.mp
    rw [hDiff]
    exact mul_nonneg (sub_nonneg.mpr hcM) (sub_nonneg.mpr h)

/-- The scalar factor in the normalized separating discriminant. -/
def factor (x y c : ℝ) : ℝ := c + 1 + 2 * x * y + (x + y) ^ 2 / (c - 1)

/-- Soundness of the separating test with exact real endpoint values. A
rational checker must certify the displayed upper bound. -/
theorem not_sep_of_test {A a v e x y X Y M T : ℝ}
    (hA : 0 < A) (hAa : A ≤ a) (hv : 0 ≤ v) (hvHalf : v ≤ 1 / 2)
    (hve : v ≤ e) (hx : 0 ≤ x) (hy : 0 ≤ y) (hxX : x ≤ X) (hyY : y ≤ Y)
    (hcM : Real.cosh a ≤ M)
    (hTest : Real.cosh (A * e) ^ 2 * max (factor X Y (Real.cosh A)) (factor X Y M) ≤
      (1 + Real.cosh A) * T ^ 2) :
    ¬ T ^ 2 * Real.sinh a ^ 2 <
      (Real.cosh a ^ 2 + x ^ 2 + y ^ 2 + 2 * Real.cosh a * x * y - 1) *
        Real.cosh (a * v) ^ 2 := by
  intro hSep
  have ha : 0 < a := hA.trans_le hAa
  have hone : 1 < Real.cosh A := by
    rw [← Real.cosh_zero, Real.cosh_lt_cosh, abs_zero, abs_of_pos hA]
    exact hA
  have hmc : Real.cosh A ≤ Real.cosh a := Real.cosh_le_cosh.mpr
    (by simpa only [abs_of_pos hA, abs_of_pos ha] using hAa)
  have hc : 0 < Real.cosh a - 1 := sub_pos.mpr (hone.trans_le hmc)
  have hdisc : Real.cosh a ^ 2 + x ^ 2 + y ^ 2 + 2 * Real.cosh a * x * y - 1 =
      (Real.cosh a - 1) * factor x y (Real.cosh a) := by
    unfold factor
    field_simp [hc.ne'] <;> ring
  have hsinh : Real.sinh a ^ 2 = (Real.cosh a - 1) * (1 + Real.cosh a) := by
    nlinarith only [Real.cosh_sq_sub_sinh_sq a]
  have hstrict : T ^ 2 * (1 + Real.cosh a) <
      factor x y (Real.cosh a) * Real.cosh (a * v) ^ 2 := by
    rw [hdisc, hsinh] at hSep
    refine lt_of_mul_lt_mul_left ?_ hc.le
    nlinarith only [hSep]
  have hfactor : 0 ≤ factor x y (Real.cosh a) := by
    unfold factor
    positivity
  have hhalf (b : ℝ) : 1 + Real.cosh b = 2 * Real.cosh (b / 2) ^ 2 := by
    have h := Real.cosh_two_mul (b / 2)
    rw [show 2 * (b / 2) = b by ring] at h
    nlinarith only [h, Real.cosh_sq_sub_sinh_sq (b / 2)]
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.cosh_pos _).le (Real.cosh_pos _).le)
    (cosh_mul_le hA.le hAa hv hvHalf) 2
  have hscaled : T ^ 2 * (1 + Real.cosh A) <
      factor x y (Real.cosh a) * Real.cosh (A * v) ^ 2 := by
    refine lt_of_mul_lt_mul_right ?_ (sq_nonneg (Real.cosh (a / 2)))
    calc
      _ = (T ^ 2 * (1 + Real.cosh a)) * Real.cosh (A / 2) ^ 2 := by
        rw [hhalf A, hhalf a]
        ring
      _ < (factor x y (Real.cosh a) * Real.cosh (a * v) ^ 2) * Real.cosh (A / 2) ^ 2 :=
        mul_lt_mul_of_pos_right hstrict (pow_pos (Real.cosh_pos _) 2)
      _ = factor x y (Real.cosh a) * (Real.cosh (a * v) * Real.cosh (A / 2)) ^ 2 := by ring
      _ ≤ factor x y (Real.cosh a) * (Real.cosh (A * v) * Real.cosh (a / 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hfactor
      _ = _ := by ring
  have hXY : factor x y (Real.cosh a) ≤ factor X Y (Real.cosh a) := by
    unfold factor
    have hprod := mul_le_mul hxX hyY hy (hx.trans hxX)
    have hsum := pow_le_pow_left₀ (add_nonneg hx hy) (add_le_add hxX hyY) 2
    have hfrac := div_le_div_of_nonneg_right hsum hc.le
    linarith only [hprod, hfrac]
  have hMax : factor X Y (Real.cosh a) ≤ max (factor X Y (Real.cosh A)) (factor X Y M) := by
    rcases le_max_iff.mp (endpoint_max (k := (X + Y) ^ 2) hone hmc hcM) with h | h
    · apply le_max_of_le_left
      unfold factor
      linarith only [h]
    · apply le_max_of_le_right
      unfold factor
      linarith only [h]
  have hCosh : Real.cosh (A * v) ≤ Real.cosh (A * e) := Real.cosh_le_cosh.mpr (by
    rw [abs_of_nonneg (mul_nonneg hA.le hv), abs_of_nonneg (mul_nonneg hA.le (hv.trans hve))]
    exact mul_le_mul_of_nonneg_left hve hA.le)
  have hCoshSq := pow_le_pow_left₀ (Real.cosh_pos _).le hCosh 2
  have hUpper := mul_le_mul (hXY.trans hMax) hCoshSq (by positivity) (hfactor.trans (hXY.trans hMax))
  nlinarith only [hscaled, hUpper, hTest]

end Bolza.KYFiniteReplay.Separating

#print axioms Bolza.KYFiniteReplay.Separating.cosh_mul_le
#print axioms Bolza.KYFiniteReplay.Separating.endpoint_max
#print axioms Bolza.KYFiniteReplay.Separating.not_sep_of_test
