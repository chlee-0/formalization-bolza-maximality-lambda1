/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace Bolza.KYBall.MassArithmetic

theorem area_lower : (12.56 : ℝ) ≤ 4 * Real.pi := by
  linarith only [Real.pi_gt_d20]

/-- The contribution from the constant mode of F is 9/A. -/
theorem frame_square {area : ℝ} (ha : 12.56 ≤ area) :
    (0.167 : ℝ) ^ 2 + 9 / area < 0.75 := by
  have hdiv : (9 : ℝ) / area ≤ 9 / 12.56 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha
  linarith only [hdiv]

/-- The concave difference between the two quadratics
dominates its chord on the unit interval. -/
theorem f_square {δ r N f : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 0.09) (hN : N ≤ 0.337)
    (hf : f ≤ 0.167 ^ 2 + 0.75 * δ ^ 2 + 2 * N * r) :
    f < (0.30 + 0.62 * δ) ^ 2 := by
  have hNr : N * r ≤ (0.337 : ℝ) * 0.09 :=
    (mul_le_mul_of_nonneg_right hN hr0).trans
      (mul_le_mul_of_nonneg_left hr1 (by norm_num))
  have hsmall : f < (0.30 : ℝ) ^ 2 + 0.75 * δ ^ 2 := by nlinarith only [hf, hNr]
  refine hsmall.trans_le ?_
  nlinarith only [hδ0, mul_nonneg hδ0 (sub_nonneg.mpr hδ1)]

theorem corrector_sqrt_upper {N : ℝ} (hN : N ≤ 0.337) : Real.sqrt (2 * N) ≤ 0.822 := by
  refine ((Real.sqrt_lt' (by norm_num : (0 : ℝ) < 0.822)).2 ?_).le
  linarith only [hN]

/-- The upper endpoint is the exact first-eigenvalue enclosure. -/
theorem linear_coefficient {lam δ N t : ℝ} (hlam : 0 ≤ lam)
    (hUpper : lam ≤ 3838887282 / 1000000000) (hδ : 0 ≤ δ)
    (hN : N ≤ 0.337) (ht0 : 0 ≤ t) (ht1 : t ≤ 0.30) :
    0.85 * 0.315 * (0.30 + 0.62 * δ) + lam * 0.315 * δ * Real.sqrt (2 * N) * t <
      0.081 + 0.47 * δ := by
  have hweight : 0 ≤ lam * 0.315 * δ :=
    mul_nonneg (mul_nonneg hlam (by norm_num)) hδ
  have hcross : lam * 0.315 * δ * Real.sqrt (2 * N) * t ≤
      (3838887282 / 1000000000 : ℝ) * 0.315 * δ * 0.822 * 0.30 := calc
    _ ≤ lam * 0.315 * δ * 0.822 * t :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (corrector_sqrt_upper hN) hweight) ht0
    _ ≤ lam * 0.315 * δ * 0.822 * 0.30 :=
      mul_le_mul_of_nonneg_left ht1 (mul_nonneg hweight (by norm_num))
    _ ≤ _ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hUpper (by norm_num)) hδ)
          (by norm_num)) (by norm_num)
  nlinarith only [hcross, hδ]

/-- The ball bound and the corrector mass suffice. -/
theorem ref_mass_bound {N h r : ℝ} (hN : N ≤ 0.337) (hh0 : 0 ≤ h)
    (hh : h ≤ 3 * r / 2) (hr : r ≤ 0.09) :
    3 + N * h ≤ 3.05 := by
  have hh' : h ≤ (3 / 2 : ℝ) * 0.09 := by linarith only [hh, hr]
  have hNh : N * h ≤ (0.337 : ℝ) * (3 / 2 * 0.09) :=
    (mul_le_mul_of_nonneg_right hN hh0).trans
      (mul_le_mul_of_nonneg_left hh' (by norm_num))
  nlinarith only [hNh]

/-- The quartic coefficient with the outward area and c bounds. -/
theorem quartic_coefficient {lam N area c : ℝ} (hlam : 0 ≤ lam)
    (hUpper : lam ≤ 3838887282 / 1000000000) (hN : N ≤ 0.337)
    (ha : 12.56 ≤ area) (hc : 0.974 ≤ c) :
    lam * (3 / 2 * 0.378 ^ 2 * N + 3.05 * 0.315 ^ 2 / (area * c)) < 0.38 := by
  have hac : (12.56 : ℝ) * 0.974 ≤ area * c :=
    mul_le_mul ha hc (by norm_num) ((show (0 : ℝ) ≤ 12.56 by norm_num).trans ha)
  have hdiv : (3.05 : ℝ) * 0.315 ^ 2 / (area * c) ≤ 3.05 * 0.315 ^ 2 / (12.56 * 0.974) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hac
  have hcorrector : (3 / 2 : ℝ) * 0.378 ^ 2 * N ≤ 3 / 2 * 0.378 ^ 2 * 0.337 :=
    mul_le_mul_of_nonneg_left hN (by norm_num)
  calc
    _ ≤ lam * (3 / 2 * 0.378 ^ 2 * 0.337 + 3.05 * 0.315 ^ 2 / (12.56 * 0.974)) :=
      mul_le_mul_of_nonneg_left (add_le_add hcorrector hdiv) hlam
    _ ≤ (3838887282 / 1000000000 : ℝ) *
        (3 / 2 * 0.378 ^ 2 * 0.337 + 3.05 * 0.315 ^ 2 / (12.56 * 0.974)) :=
      mul_le_mul_of_nonneg_right hUpper (by norm_num)
    _ < _ := by norm_num

/-- The outward bound on c follows from the bound on the stretch. -/
theorem c_lower {k t : ℝ} (hk0 : 0 ≤ k) (hk : k ≤ 0.535 * t) (ht : t ≤ 0.30) :
    0.974 ≤ 1 - k ^ 2 := by
  have hk' : k ≤ (0.535 : ℝ) * 0.30 := by linarith only [hk, ht]
  have hsq : k * k ≤ ((0.535 : ℝ) * 0.30) * (0.535 * 0.30) :=
    mul_le_mul hk' hk' hk0 (by norm_num)
  nlinarith only [hsq]

end Bolza.KYBall.MassArithmetic
