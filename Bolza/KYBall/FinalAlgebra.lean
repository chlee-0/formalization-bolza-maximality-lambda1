/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.KYBall.FinalAlgebraArea
public import Bolza.KYBall.FinalAlgebraMinimum
public import Bolza.KYBall.FinalAlgebraOffdiag
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Mul

@[expose] public section

noncomputable section

namespace Bolza.KYBall.FinalAlgebra

open scoped InnerProductSpace

private theorem choose_weight {r s c a Δ : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    {cM : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hr : 0 ≤ r) (hy : ‖y‖ = s) (ha : 84 / 25 < -c * Real.sqrt 3 * a)
    (hWeighted : ∀ e : EuclideanSpace ℝ (Fin 3), ‖e‖ ≤ 1 →
      cM e * Δ > (345 / 1000 - 155 / 100 * r - 35 / 100 * s) * r -
        222 / 100 * s ^ 2 - c * Real.sqrt 3 * a * ⟪e, y⟫_ℝ - 28 / 10 * ‖e‖ * r) :
    ∃ e : EuclideanSpace ℝ (Fin 3), ‖e‖ ≤ 1 ∧
      (345 / 1000 - 155 / 100 * r - 35 / 100 * s) * r - 222 / 100 * s ^ 2 +
        84 / 25 * max 0 (s - 5 * r / 6) < cM e * Δ := by
  by_cases hs : s ≤ 5 * r / 6
  · have hZero : ‖(0 : EuclideanSpace ℝ (Fin 3))‖ ≤ 1 := by simp
    refine ⟨0, hZero, ?_⟩
    simpa only [max_eq_left (sub_nonpos.mpr hs), norm_zero, inner_zero_left, mul_zero,
      zero_mul, add_zero, sub_zero] using hWeighted 0 hZero
  · have hSplit : 5 * r / 6 < s := lt_of_not_ge hs
    have hs0 : 0 < s := by linarith only [hSplit, hr]
    let e : EuclideanSpace ℝ (Fin 3) := s⁻¹ • y
    have heNorm : ‖e‖ = 1 := by
      change ‖s⁻¹ • y‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hs0), hy, inv_mul_cancel₀ hs0.ne']
    have heInner : ⟪e, y⟫_ℝ = s := by
      change ⟪s⁻¹ • y, y⟫_ℝ = s
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hy, pow_two,
        ← mul_assoc, inv_mul_cancel₀ hs0.ne', one_mul]
    have he : ‖e‖ ≤ 1 := heNorm.le
    refine ⟨e, he, ?_⟩
    have hBudget := hWeighted e he
    rw [heInner, heNorm] at hBudget
    rw [max_eq_right (sub_nonneg.mpr hSplit.le)]
    have hGain := mul_lt_mul_of_pos_right ha hs0
    nlinarith only [hGain, hBudget]

/-- The KY decrease bound from the weighted inequality.
The parameter `t` is the harmonic-chart tangent norm. -/
theorem decrease_of_weighted {R r t s c a Δ : ℝ} {y : EuclideanSpace ℝ (Fin 3)}
    {cM : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hr : r = t ^ 2) (ht0 : 0 < t) (htR : t ≤ R) (hR : R ≤ 3 / 10)
    (hs0 : 0 ≤ s) (hst : s ≤ t) (_hc : 0 < c) (hy : ‖y‖ = s)
    (ha : 84 / 25 < -c * Real.sqrt 3 * a)
    (hcM : ∀ e : EuclideanSpace ℝ (Fin 3), ‖e‖ ≤ 1 → 0 < cM e ∧ cM e ≤ 61 / 20)
    (hWeighted : ∀ e : EuclideanSpace ℝ (Fin 3), ‖e‖ ≤ 1 →
      cM e * Δ > (345 / 1000 - 155 / 100 * r - 35 / 100 * s) * r -
        222 / 100 * s ^ 2 - c * Real.sqrt 3 * a * ⟪e, y⟫_ℝ - 28 / 10 * ‖e‖ * r) :
    Δ > (1 / 10 - r) * max s r := by
  have hr0 : 0 < r := by rw [hr]; exact pow_pos ht0 2
  have ht : t ≤ 3 / 10 := htR.trans hR
  have hrMax : r ≤ 9 / 100 := by
    have hSum : 0 ≤ 3 / 10 + t := by linarith only [ht0]
    nlinarith only [hr, mul_nonneg (sub_nonneg.mpr ht) hSum]
  obtain ⟨e, he, hChosen⟩ := choose_weight hr0.le hy ha hWeighted
  have hMargin := FinalAlgebraMinimum.minimum_margin hr0.le hrMax hs0 (hst.trans ht)
  have hGap : 31 / 10 * ((1 / 10 - r) * max s r) < cM e * Δ := by
    have hPos : 0 < (95 / 10000 : ℝ) * r := mul_pos (by norm_num) hr0
    nlinarith only [hChosen, hMargin, hPos]
  have hTarget : 0 ≤ (1 / 10 - r) * max s r :=
    mul_nonneg (by linarith only [hrMax]) (hs0.trans (le_max_left _ _))
  apply lt_of_not_ge
  intro hΔ
  have hScale : cM e ≤ 31 / 10 := (hcM e he).2.trans (by norm_num)
  exact (not_lt_of_ge
    ((mul_le_mul_of_nonneg_left hΔ (hcM e he).1.le).trans
      (mul_le_mul_of_nonneg_right hScale hTarget))) hGap

/-- The real quadratic pairing `vᵀUv` in the coordinate basis. -/
def quadraticValue (U : Matrix (Fin 3) (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  dotProduct (v : Fin 3 → ℝ) (U.mulVec (v : Fin 3 → ℝ))

/-- The KY off-diagonal cost, with the spectral bound supplied as the two quadratic caps. -/
theorem offdiag_cost {r δ β M g : ℝ} (U : Matrix (Fin 3) (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) (_hU : U.transpose = U)
    (hr : 0 ≤ r) (hrMax : r ≤ 9 / 100)
    (hβlo : -M / 2 ≤ β) (hβhi : β ≤ M / 4) (hM : M < 251 / 100)
    (hg : g = 2218 / 1000 - 117 / 100 * r)
    (hqx : |quadraticValue U x| ≤ δ * ‖x‖ ^ 2)
    (hqy : |quadraticValue U y| ≤ δ * ‖y‖ ^ 2)
    (hSq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = r) :
    (β + g / 2) * quadraticValue U x + β * quadraticValue U y ≤ 174 / 100 * δ * r :=
  FinalAlgebraOffdiag.cost hr hrMax hβlo hβhi hM hg hqx hqy hSq

/-- The KY combination of the estimates at one weight.
The variables `δ, ey, qx, qy, xSq` stand for
`‖e‖, e·y, xᵀUx, yᵀUy, ‖x‖²`, respectively. -/
theorem combine
    {r s δ c a ey Δ lam M D J β g xSq qx qy Q refMass mass energy moment trWB : ℝ}
    (hr : 0 < r) (hrMax : r ≤ 9 / 100)
    (hD : D < 1779 / 1000) (hJ : J < 2425 / 10000) (hM : M = D + 3 * J)
    (hβlo : -M / 2 ≤ β) (hβhi : β ≤ M / 4)
    (hg : g = 2218 / 1000 - 117 / 100 * r) (hxSq : xSq = r - s ^ 2)
    (hqx : |qx| ≤ δ * xSq) (hqy : |qy| ≤ δ * s ^ 2)
    (hWeightSplit : trWB = Real.sqrt 3 * a * ey)
    (hEnergy : c * (Q - lam * refMass) ≤
      c * trWB + energy - g * (xSq - qx / 2) + (35 / 100 * s + 59 / 100 * δ) * r)
    (hMass : c * lam * (refMass - mass) ≤ 3 * moment +
      (81 / 1000 + 38 / 100 * r + 47 / 100 * δ) * r)
    (hLeading : energy + 3 * moment = (M - 9 / (4 * Real.pi)) * r + β * (qx + qy))
    (hTrace : c * mass * Δ ≥ -c * (Q - lam * refMass) - c * lam * (refMass - mass)) :
    c * mass * Δ > (345 / 1000 - 155 / 100 * r - 35 / 100 * s) * r -
      222 / 100 * s ^ 2 - c * Real.sqrt 3 * a * ey - 28 / 10 * δ * r := by
  have hMCap : M < 251 / 100 := by linarith only [hD, hJ, hM]
  have hSq : xSq + s ^ 2 = r := by rw [hxSq, sub_add_cancel]
  have hCost := FinalAlgebraOffdiag.cost hr.le hrMax hβlo hβhi hMCap hg hqx hqy hSq
  have hCentered := mul_lt_mul_of_pos_right
    (FinalAlgebraArea.centered_leading_lt hD hJ hM) hr
  have hgCap : 0 ≤ 222 / 100 - g := by linarith only [hg, hr]
  have hGain : -g * xSq ≤ -g * r + 222 / 100 * s ^ 2 := by
    rw [hxSq]
    nlinarith only [mul_nonneg hgCap (sq_nonneg s)]
  have hgMul : g * r = (2218 / 1000 - 117 / 100 * r) * r :=
    congrArg (fun z : ℝ => z * r) hg
  rw [hWeightSplit] at hEnergy
  nlinarith only [hr, hEnergy, hMass, hLeading, hTrace, hCost, hCentered, hGain, hgMul]

/-- The KY area response bound.
The eigenvalue bounds are scalar hypotheses from the first-eigenvalue enclosure. -/
theorem area_response_spectrum {c lam mu : ℝ}
    (hc : 974 / 1000 < c)
    (hlo : 3838882375554 / 1000000000000 ≤ lam)
    (hhi : lam ≤ 3838887282 / 1000000000)
    (hmuLo : 1 / (173 / 100) ≤ mu) (hmuHi : mu ≤ 1 / c) :
    |c * lam * mu - 3| ≤ 85 / 100 := by
  obtain ⟨hLower, hUpper⟩ := FinalAlgebraArea.response_interval hc hlo hhi hmuLo hmuHi
  exact abs_le.mpr ⟨by nlinarith only [hLower], by nlinarith only [hUpper]⟩

/-- The scalar variance coefficient uses `σ = 0.378` and `A = 4π`. -/
theorem variance_arithmetic :
    5 * (378 / 1000 : ℝ) ^ 2 / 4 - 1 / (4 * Real.pi) < (315 / 1000 : ℝ) ^ 2 := by
  nlinarith only [FinalAlgebraArea.inv_area_lower]

end Bolza.KYBall.FinalAlgebra
