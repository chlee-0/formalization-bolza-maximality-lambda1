/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.DiskTransferConstants
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.DiskTransferEstimate

open Real MeasureTheory Set
open DiskTransferConstants

private theorem sqrt_area_mul_sqrt_flux {ρ : ℝ} (hρ : 0 < ρ) :
    √(2 * π * (cosh ρ - 1)) * √(2 * π * (cosh ρ + 1)) = 2 * π * sinh ρ := by
  have hA : 0 ≤ 2 * π * (cosh ρ - 1) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (one_le_cosh ρ))
  have hS : 0 ≤ 2 * π * sinh ρ := by
    exact mul_nonneg (by positivity) (sinh_nonneg_iff.mpr hρ.le)
  rw [← sqrt_mul hA]
  have hsq : cosh ρ ^ 2 - 1 = sinh ρ ^ 2 := by
    linarith only [cosh_sq_sub_sinh_sq ρ]
  have hprod :
      (2 * π * (cosh ρ - 1)) * (2 * π * (cosh ρ + 1)) = (2 * π * sinh ρ) ^ 2 := by
    calc
      _ = (2 * π) ^ 2 * (cosh ρ ^ 2 - 1) := by ring
      _ = _ := by rw [hsq]; ring
  rw [hprod, sqrt_sq hS]

/-- Convert the flux bound to the bound on the circular mean derivative. -/
theorem abs_deriv_le {ρ d LΔ : ℝ} (hρ : 0 < ρ)
    (hflux : |2 * π * sinh ρ * d| ≤ LΔ * √(2 * π * (cosh ρ - 1))) :
    |d| ≤ LΔ / √(2 * π * (cosh ρ + 1)) := by
  have hflux_pos : 0 < 2 * π * sinh ρ :=
    mul_pos (by positivity) (sinh_pos_iff.mpr hρ)
  have hs : 0 < √(2 * π * (cosh ρ + 1)) := by positivity
  have hmul := mul_le_mul_of_nonneg_right hflux hs.le
  rw [abs_mul, abs_of_pos hflux_pos, mul_assoc (2 * π * sinh ρ), mul_assoc LΔ,
    sqrt_area_mul_sqrt_flux hρ,
    mul_comm LΔ (2 * π * sinh ρ)] at hmul
  exact (le_div_iff₀ hs).2 (le_of_mul_le_mul_left hmul hflux_pos)

private theorem uniform_deriv_bound {ρ d LΔ : ℝ} (hρ : 0 < ρ) (hLΔ : 0 ≤ LΔ)
    (hflux : |2 * π * sinh ρ * d| ≤ LΔ * √(2 * π * (cosh ρ - 1))) :
    |d| ≤ LΔ / (2 * √π) := by
  refine (abs_deriv_le hρ hflux).trans ?_
  apply div_le_div_of_nonneg_left hLΔ (by positivity)
  have h : 4 * π ≤ 2 * π * (cosh ρ + 1) := by
    calc
      4 * π = 2 * π * 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [one_le_cosh ρ]) (by positivity)
  have hfour : √(4 : ℝ) = 2 := by
    rw [← show (2 : ℝ) ^ 2 = 4 by norm_num, sqrt_sq (by norm_num)]
  simpa only [sqrt_mul (by norm_num : (0 : ℝ) ≤ 4) π, hfour] using
    sqrt_le_sqrt h

private theorem central_difference {b : ℝ → ℝ} {C ρ : ℝ}
    (hb : ContinuousOn b (Icc 0 1)) (hd : DifferentiableOn ℝ b (Ioo 0 1))
    (hC : 0 ≤ C) (hbound : ∀ r ∈ Ioo (0 : ℝ) 1, |deriv b r| ≤ C)
    (hρ : ρ ∈ Icc (0 : ℝ) 1) : |b 0 - b ρ| ≤ C := by
  obtain hr | hr := hρ.1.eq_or_lt
  · simpa only [← hr, sub_self, abs_zero] using hC
  · obtain ⟨r, hr', hm⟩ := exists_deriv_eq_slope b hr
      (hb.mono fun _ hs => ⟨hs.1, hs.2.trans hρ.2⟩)
      (hd.mono fun _ hs => ⟨hs.1, hs.2.trans_le hρ.2⟩)
    have h := hbound r ⟨hr'.1, hr'.2.trans_le hρ.2⟩
    rw [hm, sub_zero, abs_div, abs_of_pos hr] at h
    rw [abs_sub_comm]
    exact ((div_le_iff₀ hr).mp h).trans (mul_le_of_le_one_right hC hρ.2)

private theorem integral_sinh_unit : (∫ r in (0 : ℝ)..1, sinh r) = cosh 1 - 1 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_cosh r)
    (continuous_sinh.intervalIntegrable 0 1), cosh_zero]

private theorem weighted_central_difference {b : ℝ → ℝ} {C : ℝ}
    (hb : ContinuousOn b (Icc 0 1))
    (hbound : ∀ ρ ∈ Icc (0 : ℝ) 1, |b 0 - b ρ| ≤ C) :
    |(cosh 1 - 1) * b 0 - (∫ ρ in (0 : ℝ)..1, sinh ρ * b ρ)| ≤ (cosh 1 - 1) * C := by
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have h₁ : IntervalIntegrable (fun ρ => sinh ρ * b 0) volume 0 1 :=
    (continuous_sinh.mul continuous_const).intervalIntegrable 0 1
  have h₂ : IntervalIntegrable (fun ρ => sinh ρ * b ρ) volume 0 1 :=
    (continuous_sinh.continuousOn.mul hb).intervalIntegrable_of_Icc h01
  have h : ContinuousOn (fun ρ => sinh ρ * (b 0 - b ρ)) (Icc 0 1) :=
    continuous_sinh.continuousOn.mul (continuousOn_const.sub hb)
  have heq :
      (∫ ρ in (0 : ℝ)..1, sinh ρ * (b 0 - b ρ)) =
        (cosh 1 - 1) * b 0 - (∫ ρ in (0 : ℝ)..1, sinh ρ * b ρ) := by
    simp_rw [mul_sub]
    rw [intervalIntegral.integral_sub h₁ h₂, intervalIntegral.integral_mul_const,
      integral_sinh_unit]
  rw [← heq]
  calc
    _ ≤ ∫ ρ in (0 : ℝ)..1, ‖sinh ρ * (b 0 - b ρ)‖ := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm h01
          (f := fun ρ => sinh ρ * (b 0 - b ρ)) (μ := volume)
    _ ≤ ∫ ρ in (0 : ℝ)..1, sinh ρ * C := by
      apply intervalIntegral.integral_mono_on h01
        (h.norm.intervalIntegrable_of_Icc h01)
        ((continuous_sinh.mul continuous_const).intervalIntegrable 0 1)
      intro ρ hρ
      have hs := sinh_nonneg_iff.mpr hρ.1
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hs]
      exact mul_le_mul_of_nonneg_left (hbound ρ hρ) hs
    _ = _ := by rw [intervalIntegral.integral_mul_const, integral_sinh_unit]

private theorem compare_central_to_disk_mean {b : ℝ → ℝ} {D C : ℝ}
    (hb : ContinuousOn b (Icc 0 1))
    (hbound : ∀ ρ ∈ Icc (0 : ℝ) 1, |b 0 - b ρ| ≤ C)
    (hmean : D = 2 * π * ∫ ρ in (0 : ℝ)..1, sinh ρ * b ρ) :
    |b 0| ≤ |D| / (2 * π * (cosh 1 - 1)) + C := by
  let W := cosh 1 - 1
  let I := ∫ ρ in (0 : ℝ)..1, sinh ρ * b ρ
  have hW : 0 < W := by dsimp only [W]; linarith only [cosh_one_gt_three_halves]
  have hp : 0 < 2 * π := by positivity
  have hΔ : |W * b 0 - I| ≤ W * C := weighted_central_difference hb hbound
  have htri : W * |b 0| ≤ |I| + W * C := by
    calc
      W * |b 0| = |(W * b 0 - I) + I| := by rw [sub_add_cancel, abs_mul, abs_of_pos hW]
      _ ≤ |W * b 0 - I| + |I| := abs_add_le _ _
      _ ≤ _ := by linarith only [hΔ]
  have hmean' : |D| / (2 * π * (cosh 1 - 1)) = |I| / W := by
    change |D| / (2 * π * W) = |I| / W
    rw [show D = 2 * π * I from hmean, abs_mul, abs_of_pos hp]
    field_simp [hp.ne', hW.ne'] <;> ring
  rw [hmean', div_add' _ _ _ hW.ne']
  apply (le_div_iff₀ hW).2
  linarith only [htri]

/-- The disk transfer estimate of KY.
The flux and the disk mean are expressed in the hyperbolic radius. -/
theorem disk_transfer {b : ℝ → ℝ} {D L LΔ : ℝ}
    (hb : ContinuousOn b (Icc 0 1)) (hd : DifferentiableOn ℝ b (Ioo 0 1))
    (hflux : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      |2 * π * sinh ρ * deriv b ρ| ≤ LΔ * √(2 * π * (cosh ρ - 1)))
    (hmean : D = 2 * π * ∫ ρ in (0 : ℝ)..1, sinh ρ * b ρ)
    (hD : |D| ≤ L * √(2 * π * (cosh 1 - 1))) (hL : 0 ≤ L) (hLΔ : 0 ≤ LΔ) :
    |b 0| ≤ L / √(2 * π * (cosh 1 - 1)) + LΔ / (2 * √π) ∧
      L / √(2 * π * (cosh 1 - 1)) + LΔ / (2 * √π) ≤
        (6 / 10) * L + (3 / 10) * LΔ := by
  refine ⟨?_, disk_transfer_rounding hL hLΔ⟩
  have hbound : ∀ ρ ∈ Icc (0 : ℝ) 1, |b 0 - b ρ| ≤ LΔ / (2 * √π) :=
    fun ρ hρ => central_difference hb hd (by positivity)
      (fun r hr => uniform_deriv_bound hr.1 hLΔ (hflux r hr)) hρ
  refine (compare_central_to_disk_mean hb hbound hmean).trans (add_le_add ?_ le_rfl)
  let S : ℝ := 2 * π * (cosh 1 - 1)
  have hS : 0 < S := unit_disk_area_pos
  have hs : 0 < √S := sqrt_pos.2 hS
  have hcancel : (L / √S) * S = L * √S := by
    calc
      (L / √S) * S = (L / √S) * (√S * √S) := by rw [mul_self_sqrt hS.le]
      _ = L * √S := by rw [← mul_assoc, div_mul_cancel₀ _ hs.ne']
  calc
    |D| / S ≤ (L * √S) / S := (div_le_div_iff_of_pos_right hS).2 hD
    _ = L / √S := (div_eq_iff hS.ne').2 hcancel.symm

end Bolza.KYBall.DiskTransferEstimate
