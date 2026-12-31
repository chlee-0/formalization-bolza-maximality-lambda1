/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.ThinBalancedCut.Integrals
open MeasureTheory

/-- Weighted mass deficit of the sine transition on the unsaturated interval. -/
def deficit (W : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..W, Real.cos (Real.pi * r / (2 * W)) ^ 2 * Real.cosh r

/-- Weighted squared radial derivative of the same transition. -/
def energy (W : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..W,
    (Real.pi / (2 * W)) ^ 2 * Real.cos (Real.pi * r / (2 * W)) ^ 2 * Real.cosh r

private def primitive (k r : ℝ) : ℝ :=
  (Real.sinh r + (Real.sinh r * Real.cos (k * r) +
    k * Real.cosh r * Real.sin (k * r)) / (1 + k ^ 2)) / 2

private theorem primitive_derivative (k r : ℝ) :
    HasDerivAt (primitive k) (Real.cos (k * r / 2) ^ 2 * Real.cosh r) r := by
  have hkr : HasDerivAt (fun t : ℝ => k * t) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  have hc := (Real.hasDerivAt_cos (k * r)).comp r hkr
  have hs := (Real.hasDerivAt_sin (k * r)).comp r hkr
  have h := ((Real.hasDerivAt_sinh r).add
    ((((Real.hasDerivAt_sinh r).mul hc).add
      (((Real.hasDerivAt_cosh r).const_mul k).mul hs)).div_const (1 + k ^ 2))).div_const 2
  have htrig : Real.cos (k * r) = 2 * Real.cos (k * r / 2) ^ 2 - 1 := by
    simpa only [show 2 * (k * r / 2) = k * r by ring] using
      (Real.cos_two_mul (x := k * r / 2))
  have hvalue :
      (Real.cosh r +
        (Real.cosh r * Real.cos (k * r) + Real.sinh r * (-Real.sin (k * r) * k) +
          (k * Real.sinh r * Real.sin (k * r) + k * Real.cosh r * (Real.cos (k * r) * k))) /
            (1 + k ^ 2)) / 2 =
        Real.cos (k * r / 2) ^ 2 * Real.cosh r := by
    rw [htrig]
    have hn : 1 + k ^ 2 ≠ 0 := by positivity
    field_simp
    <;> ring
  change HasDerivAt (primitive k) _ r at h
  rw [← hvalue]
  exact h

theorem deficit_eq {W : ℝ} (hW : 0 < W) :
    deficit W = Real.pi ^ 2 * Real.sinh W / (2 * (W ^ 2 + Real.pi ^ 2)) := by
  have hW0 : W ≠ 0 := hW.ne'
  have hderiv (r : ℝ) (hr : r ∈ Set.uIcc 0 W) :
      HasDerivAt (primitive (Real.pi / W))
        (Real.cos (Real.pi * r / (2 * W)) ^ 2 * Real.cosh r) r := by
    rw [show Real.pi * r / (2 * W) = (Real.pi / W) * r / 2 by
      field_simp <;> ring]
    exact primitive_derivative _ _
  have hi : IntervalIntegrable (fun r : ℝ =>
      Real.cos (Real.pi * r / (2 * W)) ^ 2 * Real.cosh r) volume 0 W :=
    (show Continuous (fun r : ℝ =>
      Real.cos (Real.pi * r / (2 * W)) ^ 2 * Real.cosh r) by fun_prop).intervalIntegrable _ _
  rw [deficit, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
  simp only [primitive]
  rw [div_mul_cancel₀ Real.pi hW0]
  simp only [mul_zero, Real.sinh_zero, Real.cos_pi, Real.sin_pi, Real.sin_zero,
    zero_mul, mul_zero, add_zero, zero_div, sub_zero]
  have hsum : W ^ 2 + Real.pi ^ 2 ≠ 0 := by positivity
  have hsum' : 1 + (Real.pi / W) ^ 2 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem energy_eq (W : ℝ) : energy W = (Real.pi / (2 * W)) ^ 2 * deficit W := by
  unfold energy deficit
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  ring

theorem profile_deficit_eq (W r : ℝ) :
    1 - Real.sin (Real.pi * r / (2 * W)) ^ 2 =
      Real.cos (Real.pi * r / (2 * W)) ^ 2 := by
  linarith [Real.sin_sq_add_cos_sq (Real.pi * r / (2 * W))]

end Bolza.ThinBalancedCut.Integrals
