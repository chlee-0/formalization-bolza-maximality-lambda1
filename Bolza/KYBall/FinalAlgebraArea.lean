/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

public section

namespace Bolza.KYBall.FinalAlgebraArea

/-- A rational lower enclosure for the reciprocal Bolza area. -/
theorem inv_area_lower : (7957 / 100000 : ℝ) < 1 / (4 * Real.pi) := by
  have hArea : 0 < 4 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  apply (lt_div_iff₀ hArea).2
  linarith only [Real.pi_lt_d20]

/-- The separate bounds on `D` and `J` give the strict margin used in KY. -/
theorem centered_leading_lt {D J M : ℝ}
    (hD : D < 1779 / 1000) (hJ : J < 2425 / 10000) (hM : M = D + 3 * J) :
    M - 9 / (4 * Real.pi) < 1779 / 1000 + 12 / 1000 := by
  have hArea : (9 : ℝ) / (4 * Real.pi) = 9 * (1 / (4 * Real.pi)) := by
    rw [mul_one_div]
  rw [hArea]
  linarith only [hD, hJ, hM, inv_area_lower]

/-- Scalar interval endpoints for the area response estimate. -/
theorem response_interval {c lam mu : ℝ}
    (hc : 974 / 1000 < c)
    (hlo : 3838882375554 / 1000000000000 ≤ lam) (hhi : lam ≤ 3838887282 / 1000000000)
    (hmuLo : 1 / (173 / 100) ≤ mu) (hmuHi : mu ≤ 1 / c) :
    3 - 85 / 100 ≤ c * lam * mu ∧ c * lam * mu ≤ 3 + 85 / 100 := by
  have hc0 : 0 < c := by linarith only [hc]
  have hlam0 : 0 ≤ lam := by linarith only [hlo]
  have hcl : (974 / 1000 : ℝ) * (3838882375554 / 1000000000000) ≤ c * lam :=
    mul_le_mul hc.le hlo (by norm_num) hc0.le
  have hLower := mul_le_mul hcl hmuLo (by norm_num : (0 : ℝ) ≤ 1 / (173 / 100))
    (mul_nonneg hc0.le hlam0)
  have hUpper : c * mu ≤ 1 := by
    simpa only [mul_comm] using (le_div_iff₀ hc0).mp hmuHi
  constructor
  · nlinarith only [hLower]
  · calc
      c * lam * mu = (c * mu) * lam := by rw [mul_right_comm]
      _ ≤ 1 * lam := mul_le_mul_of_nonneg_right hUpper hlam0
      _ ≤ _ := by linarith only [hhi]

end Bolza.KYBall.FinalAlgebraArea
