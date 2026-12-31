/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.BolzaTriangleGeometryBase
import Bolza.ThinPartCayleySchwarz
import Bolza.KYBall.KYInverseSchwarzRows

/-! Read the scale at the order-two vertex of the finer octagon
chamber, where the Euler arguments lie strictly inside the unit disk. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMidpointScale

open Complex
open SpectralTrace.BolzaTriangleGeometryBase (edgeHeight inverseEdgeHeight edgeMidpoint
  edgeHeight_pos one_lt_edgeHeight edgeHeight_mul_inverse height_sum_mul_sin sin_theta_pos)
open R2AOctagonGenerators.MatrixBase (theta)
open R2EOctagonBelyiSide.Points (vertical)
open ThinPartCayleySchwarz (toDisk)
open ThinPartVertexEulerIntegral (euler_ofReal realEuler)
open KYInverseSchwarzRows (squareInverse upperEuler lowerEuler)

private def chi : ℝ := Real.sqrt 2 - 1

private theorem chi_bounds : 0 < chi ∧ chi < 1 := by
  unfold chi
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor <;> nlinarith [Real.sqrt_nonneg (2 : ℝ)]

private theorem disk_edgeMidpoint :
    toDisk UpperHalfPlane.I edgeMidpoint =
      (((edgeHeight - 1) / (edgeHeight + 1) : ℝ) : ℂ) := by
  unfold toDisk edgeMidpoint vertical
  rw [UpperHalfPlane.coe_I, Complex.conj_I]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one]
  change ((edgeHeight : ℂ) * I - I) / ((edgeHeight : ℂ) * I - -I) =
    ((edgeHeight : ℂ) - 1) / ((edgeHeight : ℂ) + 1)
  rw [show (edgeHeight : ℂ) * I - I = ((edgeHeight : ℂ) - 1) * I by ring,
    show (edgeHeight : ℂ) * I - -I = ((edgeHeight : ℂ) + 1) * I by ring]
  exact mul_div_mul_right _ _ I_ne_zero

theorem disk_edgeMidpoint_sq :
    toDisk UpperHalfPlane.I edgeMidpoint ^ 2 =
      (((Real.sqrt 2 - 1) / (1 + Real.sqrt (2 - Real.sqrt 2)) ^ 2 : ℝ) : ℂ) := by
  let s := Real.sin theta
  have hs : 0 < s := sin_theta_pos
  have hEdge : (edgeHeight ^ 2 + 1) * s = edgeHeight := by
    have h := congrArg (fun d : ℝ => edgeHeight * d) height_sum_mul_sin
    change edgeHeight * ((edgeHeight + inverseEdgeHeight) * s) = edgeHeight * 1 at h
    calc
      (edgeHeight ^ 2 + 1) * s = edgeHeight * ((edgeHeight + inverseEdgeHeight) * s) := by
        rw [← edgeHeight_mul_inverse]
        ring
      _ = edgeHeight := by simpa only [mul_one] using h
  have hS : 2 * s = Real.sqrt (2 - Real.sqrt 2) := by
    dsimp [s]
    rw [theta, Real.sin_pi_div_eight]
    ring
  have hc : 1 - (2 * s) ^ 2 = chi := by
    rw [hS, Real.sq_sqrt]
    · unfold chi
      ring
    · have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [Real.sqrt_nonneg (2 : ℝ)]
  rw [disk_edgeMidpoint, ← Complex.ofReal_pow]
  congr 1
  change ((edgeHeight - 1) / (edgeHeight + 1)) ^ 2 =
    chi / (1 + Real.sqrt (2 - Real.sqrt 2)) ^ 2
  rw [← hS, ← hc]
  have h₁ : edgeHeight + 1 ≠ 0 := (add_pos edgeHeight_pos zero_lt_one).ne'
  have h₂ : 1 + 2 * s ≠ 0 := ne_of_gt (by linarith only [hs])
  rw [div_pow]
  apply (div_eq_div_iff (pow_ne_zero _ h₁) (pow_ne_zero _ h₂)).mpr
  linear_combination (4 + 8 * s) * hEdge

/-- Once the marked inverse relation is preserved at the finer
axis vertex, this formula gives its scale from interior Euler values. -/
theorem scale_eq_of_midpoint {C : ℝ} (hC : 0 < C)
    (hMid : squareInverse C (((Real.sqrt 2 - 1 : ℝ) : ℂ)) =
      toDisk UpperHalfPlane.I edgeMidpoint ^ 2) :
    C = (1 + Real.sqrt (2 - Real.sqrt 2)) ^ 2 *
      ((upperEuler (((Real.sqrt 2 - 1 : ℝ) : ℂ) ^ 4)).re /
        (lowerEuler (((Real.sqrt 2 - 1 : ℝ) : ℂ) ^ 4)).re) ^ 2 := by
  have hx : chi ^ 4 < 1 := by
    simpa only [one_pow] using
      (pow_lt_pow_left₀ chi_bounds.2 chi_bounds.1.le (show 4 ≠ 0 by decide))
  have hUpper : upperEuler ((chi : ℂ) ^ 4) =
      (realEuler (1 / 4) (3 / 8) (9 / 8) (chi ^ 4) : ℂ) := by
    rw [← Complex.ofReal_pow, upperEuler, euler_ofReal _ _ _ _ hx]
  have hLower : lowerEuler ((chi : ℂ) ^ 4) =
      (realEuler (1 / 8) (1 / 4) (7 / 8) (chi ^ 4) : ℂ) := by
    rw [← Complex.ofReal_pow, lowerEuler, euler_ofReal _ _ _ _ hx]
  change squareInverse C (chi : ℂ) = _ at hMid
  rw [disk_edgeMidpoint_sq, squareInverse, hUpper, hLower, ← Complex.ofReal_div,
    ← Complex.ofReal_div, ← Complex.ofReal_pow, ← Complex.ofReal_mul] at hMid
  have hEq := Complex.ofReal_injective hMid
  change C = (1 + Real.sqrt (2 - Real.sqrt 2)) ^ 2 *
    ((upperEuler ((chi : ℂ) ^ 4)).re / (lowerEuler ((chi : ℂ) ^ 4)).re) ^ 2
  rw [hUpper, hLower, Complex.ofReal_re, Complex.ofReal_re]
  have hd : 1 + Real.sqrt (2 - Real.sqrt 2) ≠ 0 := by positivity
  change _ = chi / _ at hEq
  field_simp [hC.ne', hd] at hEq
  exact mul_left_cancel₀ chi_bounds.1.ne' (by linear_combination -hEq)

end Bolza.KYBall.KYNativeZMidpointScale

#print axioms Bolza.KYBall.KYNativeZMidpointScale.disk_edgeMidpoint_sq
#print axioms Bolza.KYBall.KYNativeZMidpointScale.scale_eq_of_midpoint
