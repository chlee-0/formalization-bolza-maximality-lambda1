/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.SpectralTrace.SigmaCapNumericsComparison
public import Bolza.SpectralTrace.SigmaCapNumericsElliptic
public import Bolza.SpectralTrace.SigmaCapNumericsRemovable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The spline identity term and standard-representation elliptic bound
from the rotation-sector-gap proof. -/

@[expose] public section

noncomputable section

namespace Bolza.SpectralTrace.SigmaCapNumerics

open Set MeasureTheory

abbrev spline : ℝ → ℝ := SigmaCapNumericsSpline.spline

theorem spline_even : Function.Even spline := SigmaCapNumericsSpline.spline_even

theorem spline_nonneg (x : ℝ) : 0 ≤ spline x := SigmaCapNumericsSpline.spline_nonneg x

theorem spline_eq_zero {x : ℝ} (h : 6 / 5 ≤ |x|) : spline x = 0 :=
  SigmaCapNumericsSpline.spline_eq_zero h

theorem spline_contDiff : ContDiff ℝ 2 spline := SigmaCapNumericsSmooth.spline_contDiff

theorem deriv_spline_nonpos {x : ℝ} (hx : 0 ≤ x) : deriv spline x ≤ 0 :=
  SigmaCapNumericsSmooth.deriv_spline_nonpos hx

theorem integral_spline : (∫ x, spline x) = 1 := SigmaCapNumericsMass.integral_spline

theorem integral_spline_Ioc_half : (∫ x in (0 : ℝ)..(3 / 5), spline x) = 11 / 24 :=
  SigmaCapNumericsMass.integral_spline_Ioc_half

theorem integral_spline_Ioi : (∫ x in Ioi (0 : ℝ), spline x) = 1 / 2 :=
  SigmaCapNumericsMass.integral_spline_Ioi

theorem identity_integrable :
    IntegrableOn (fun x => deriv spline x / Real.sinh (x / 2)) (Ioi (0 : ℝ)) :=
  SigmaCapNumericsRemovable.identity_integrable

theorem identity_integrand_continuous_extension :
    ∃ F : ℝ → ℝ, Continuous F ∧ EqOn F (fun x => deriv spline x / Real.sinh (x / 2)) (Ioi 0) :=
  SigmaCapNumericsRemovable.identity_integrand_continuous_extension

theorem identity_comparison_integral :
    (∫ x in Ioi (0 : ℝ), -deriv spline x / x) = (50 / 9) * Real.log 2 :=
  SigmaCapNumericsComparison.comparison_integral SigmaCapNumericsRemovable.comparison_integrable

private theorem identity_pointwise {x : ℝ} (hx : 0 < x) :
    -(1 / 8) * (deriv spline x / Real.sinh (x / 2)) ≤ (1 / 4) * (-deriv spline x / x) := by
  have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ x / 2 by linarith)
  have hd : 0 ≤ -deriv spline x := neg_nonneg.mpr (deriv_spline_nonpos hx.le)
  calc
    _ = (1 / 8) * (-deriv spline x / Real.sinh (x / 2)) := by ring
    _ ≤ (1 / 8) * (-deriv spline x / (x / 2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hd (by linarith) hs) (by norm_num)
    _ = _ := by field_simp [hx.ne'] <;> ring

theorem identity_bound :
    -(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv spline x / Real.sinh (x / 2)) < 35 / 36 := by
  have hi : IntegrableOn (fun x => -(1 / 8) * (deriv spline x / Real.sinh (x / 2)))
      (Ioi (0 : ℝ)) := Integrable.const_mul identity_integrable (-(1 / 8))
  have hc : IntegrableOn (fun x => (1 / 4) * (-deriv spline x / x)) (Ioi (0 : ℝ)) :=
    Integrable.const_mul SigmaCapNumericsRemovable.comparison_integrable (1 / 4)
  have hle := setIntegral_mono_on hi hc measurableSet_Ioi
    (fun _ hx => identity_pointwise hx)
  simp only [integral_const_mul, identity_comparison_integral] at hle
  exact hle.trans_lt (by linarith only [Real.log_two_lt_d9])

abbrev kα : ℝ → ℝ → ℝ := SigmaCapNumericsKernel.kα

abbrev s : ℝ := SigmaCapNumericsKernel.s

abbrev kσ : ℝ → ℝ := SigmaCapNumericsKernel.kσ

theorem kσ_nonpos {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 6 / 5) : kσ x ≤ 0 :=
  SigmaCapNumericsKernel.kσ_nonpos hx h

theorem kσ_le {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 3 / 5) : kσ x ≤ -19 / 48 :=
  SigmaCapNumericsKernel.kσ_le hx h

theorem elliptic_integrable : IntegrableOn (fun x => spline x * kσ x) (Ioi (0 : ℝ)) :=
  SigmaCapNumericsElliptic.elliptic_integrable

theorem elliptic_bound : (∫ x in Ioi (0 : ℝ), spline x * kσ x) ≤ -209 / 1152 :=
  SigmaCapNumericsElliptic.elliptic_bound

theorem cap_numeric :
    -(1 / 8) * (∫ x in Ioi (0 : ℝ), deriv spline x / Real.sinh (x / 2)) +
      (∫ x in Ioi (0 : ℝ), spline x * kσ x) < 911 / 1152 := by
  linarith only [identity_bound, elliptic_bound]

end Bolza.SpectralTrace.SigmaCapNumerics
