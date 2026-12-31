/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZChart
import Bolza.KYBall.TrialCertificate.SquareChart

/-! Match the forward branch and its planar weight with the existing
first-sheet stereographic integration chart. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZPlanarAlignment

open Complex
open KYNativeZChart (branch length)
open TrialCertificate.SquareChart (gnomonic point jacobian)
open ThinPartGnomonicJacobian (H projectPlane)
open ThinPartRealModel (coordinates)

private theorem projectLength (q t : ℝ) : H (gnomonic (q ^ 2, t)) = length q t := by
  unfold H length gnomonic
  congr 1
  ring

theorem point_eq_branch (q t : ℝ) : point (q ^ 2, t) = coordinates (branch q t) := by
  rw [point, projectPlane, projectLength, KYNativeZChart.branch_eq]
  apply Prod.ext
  · change q ^ 2 / (length q t + 1) =
      (((q ^ 2 / (1 + length q t) : ℝ) : ℂ) * (1 + I * (t : ℂ))).re
    simp only [mul_re, add_re, ofReal_re, ofReal_im, I_re, I_im, one_re,
      zero_mul, mul_zero, sub_zero, add_zero, mul_one]
    rw [add_comm (length q t) 1]
  · change q ^ 2 * t / (length q t + 1) =
      (((q ^ 2 / (1 + length q t) : ℝ) : ℂ) * (1 + I * (t : ℂ))).im
    simp only [mul_im, add_im, ofReal_re, ofReal_im, I_re, I_im, one_im,
      zero_mul, mul_zero, one_mul, add_zero, zero_add, mul_re]
    rw [add_comm (length q t) 1, div_mul_eq_mul_div]

theorem planar_weight (q t : ℝ) :
    (2 * q) * jacobian (q ^ 2, t) = (2 * q ^ 3) / (length q t * (length q t + 1) ^ 2) := by
  rw [jacobian, projectLength, ← mul_div_assoc]
  congr 1
  ring

end Bolza.KYBall.KYNativeZPlanarAlignment

#print axioms Bolza.KYBall.KYNativeZPlanarAlignment.point_eq_branch
#print axioms Bolza.KYBall.KYNativeZPlanarAlignment.planar_weight
