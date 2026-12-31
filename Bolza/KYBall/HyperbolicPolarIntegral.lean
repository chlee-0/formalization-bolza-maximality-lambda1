/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.CayleyRestriction
import Bolza.KYBall.EuclideanPolarIntegral
import Bolza.KYBall.RadialCoordinates
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

noncomputable section

namespace Bolza.KYBall.HyperbolicPolarIntegral

open Complex MeasureTheory Metric Real Set
open scoped UpperHalfPlane
open RadialCoordinates
open ThinPartCayleySchwarz (fromDisk)

private theorem density_toReal (u : ℂ) :
    (ENNReal.ofReal (WPDiskMeanValue.density u)).toReal = WPDiskMeanValue.density u :=
  ENNReal.toReal_ofReal (div_nonneg (by norm_num) (sq_nonneg _))

/-- The Cayley chart transports the hyperbolic area of each disk. -/
theorem integral_cayley {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (z : ℍ) (r : ℝ) {f : ℍ → E}
    (hf : IntegrableOn f (ball z r)) :
    (∫ w in ball z r, f w) =
      ∫ u in ball (0 : ℂ) (diskRadius r), WPDiskMeanValue.density u • f (fromDisk z u) := by
  change Integrable f ((volume : Measure ℍ).restrict (ball z r)) at hf
  rw [← CayleyRestriction.fromDisk_ball_map z r] at hf ⊢
  rw [integral_map (CayleyRestriction.fromDisk_ball_aemeasurable z r) hf.aestronglyMeasurable,
    WPDiskVolume.diskMeasure, integral_withDensity_eq_integral_toReal_smul
      WPDiskVolume.density_measurable (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_ball fun u _ =>
    congrArg (fun d : ℝ => d • f (fromDisk z u)) (density_toReal u)

theorem integrable_closedDisk {E : Type*} [NormedAddCommGroup E] {f : ℍ → E}
    (hf : Continuous f) (z : ℍ) (r : ℝ) : IntegrableOn f (ball z r) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set
    ball_subset_closedBall

private theorem continuousOn_cayley (z : ℍ) :
    ContinuousOn (fromDisk z) (ball (0 : ℂ) 1) :=
  fun u hu => (WPDiskVolume.fromDisk_real_analyticAt z u
    (mem_ball_zero_iff.1 hu)).continuousAt.continuousWithinAt

private theorem integrable_weighted {f : ℍ → ℝ} (hf : Continuous f) (z : ℍ) (r : ℝ) :
    IntegrableOn (fun u => WPDiskMeanValue.density u * f (fromDisk z u))
      (ball (0 : ℂ) (diskRadius r)) := by
  have hs : closedBall (0 : ℂ) (diskRadius r) ⊆ ball 0 1 :=
    fun _ hu => mem_ball.2 ((mem_closedBall.1 hu).trans_lt (Real.tanh_lt_one _))
  have hden : ContinuousOn WPDiskMeanValue.density (ball (0 : ℂ) 1) := by
    refine continuousOn_const.div ((continuousOn_const.sub
      (continuous_norm.continuousOn.pow 2)).pow 2) ?_
    intro u hu
    have hsq : ‖u‖ ^ 2 < 1 := by
      simpa only [one_pow] using
        (sq_lt_sq₀ (norm_nonneg u) zero_le_one).2 (mem_ball_zero_iff.1 hu)
    exact pow_ne_zero 2 (sub_pos.mpr hsq).ne'
  have hcont : ContinuousOn (fun u => WPDiskMeanValue.density u * f (fromDisk z u))
      (closedBall (0 : ℂ) (diskRadius r)) :=
    (hden.mul (hf.comp_continuousOn (continuousOn_cayley z))).mono hs
  exact (hcont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall

private def diskWeight (z : ℍ) (f : ℍ → ℝ) (t : ℝ) : ℝ :=
  (2 * π * t) * (4 / (1 - t ^ 2) ^ 2) * circleAverage (f ∘ fromDisk z) 0 t

private theorem diskWeight_continuousOn {f : ℍ → ℝ} (hf : Continuous f) (z : ℍ) (r : ℝ) :
    ContinuousOn (diskWeight z f) (Icc 0 (diskRadius r)) := by
  have hmean : ContinuousOn (circleAverage (f ∘ fromDisk z) 0) (Icc 0 (diskRadius r)) := by
    refine ((hf.comp_continuousOn (continuousOn_cayley z)).mono (fun u hu => ?_)).circleAverage
      fun _ ht => ht.1
    change ‖u - 0‖ ∈ Icc (0 : ℝ) (diskRadius r) at hu
    exact mem_ball_zero_iff.2 ((by simpa only [sub_zero] using hu.2 : ‖u‖ ≤ diskRadius r).trans_lt
      (Real.tanh_lt_one _))
  refine ((continuousOn_const.mul continuousOn_id).mul
    (continuousOn_const.div ((continuousOn_const.sub (continuousOn_id.pow 2)).pow 2) ?_)).mul hmean
  intro t ht
  have ht₁ : t < 1 := ht.2.trans_lt (Real.tanh_lt_one (r / 2))
  have hsq : t ^ 2 < 1 := by
    simpa only [one_pow] using (sq_lt_sq₀ ht.1 zero_le_one).2 ht₁
  exact pow_ne_zero 2 (sub_pos.mpr hsq).ne'

private theorem diskWeight_average {z : ℍ} {f : ℍ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    (2 * π * t) • circleAverage (fun u => WPDiskMeanValue.density u * f (fromDisk z u)) 0 t =
      diskWeight z f t := by
  have he : circleAverage (fun u => WPDiskMeanValue.density u * f (fromDisk z u)) 0 t =
      circleAverage (fun u => (4 / (1 - t ^ 2) ^ 2) • f (fromDisk z u)) 0 t := by
    apply circleAverage_congr_sphere
    intro u hu
    have hn : ‖u‖ = t := mem_sphere_zero_iff_norm.1 (by simpa only [abs_of_nonneg ht] using hu)
    simp only [WPDiskMeanValue.density, hn, smul_eq_mul]
  rw [he, circleAverage_fun_smul]
  simp only [diskWeight, Function.comp_def, smul_eq_mul, mul_assoc]

theorem integral_eq_radial_mean (z : ℍ) {f : ℍ → ℝ} (hf : Continuous f) {r : ℝ} (hr : 0 ≤ r) :
    (∫ w in ball z r, f w) = ∫ t in (0 : ℝ)..r, 2 * π * Real.sinh t * circleMean z f t := by
  have hs : 0 ≤ diskRadius r := by simpa only [radius_zero] using radius_mono hr
  rw [integral_cayley z r (integrable_closedDisk hf z r)]
  change (∫ u in ball (0 : ℂ) (diskRadius r), WPDiskMeanValue.density u * f (fromDisk z u)) = _
  rw [EuclideanPolarIntegral.integral_eq_circleAverage hs (integrable_weighted hf z r)]
  calc
    _ = ∫ t in (0 : ℝ)..diskRadius r, diskWeight z f t := by
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hs]
      exact fun _ ht => diskWeight_average ht.1
    _ = ∫ t in (0 : ℝ)..r, diskWeight z f (diskRadius t) * diskRadiusDeriv t := by
      symm
      have h := intervalIntegral.integral_comp_mul_deriv'
        (a := (0 : ℝ)) (b := r) (g := diskWeight z f)
        (fun t _ => hasDerivAt_radius t) continuous_radiusDeriv.continuousOn
        ((diskWeight_continuousOn hf z r).mono (by
          rw [uIcc_of_le hr]
          rintro _ ⟨t, ht, rfl⟩
          exact ⟨by simpa only [radius_zero] using radius_mono ht.1, radius_mono ht.2⟩))
      simpa only [radius_zero, Function.comp_apply] using h
    _ = _ := by
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only [diskWeight, circleMean]
      rw [← radius_jacobian t]
      ring

theorem disk_area (z : ℍ) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure ℍ).real (ball z r) = 2 * π * (Real.cosh r - 1) := by
  have h := integral_eq_radial_mean z (f := fun _ => (1 : ℝ)) continuous_const hr
  simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul, mul_one,
    circleMean, Function.comp_def, circleAverage_const, intervalIntegral.integral_const_mul] at h
  have hs := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => Real.hasDerivAt_cosh t) (Real.continuous_sinh.intervalIntegrable (μ := volume) 0 r)
  simpa only [hs, Real.cosh_zero] using h

end Bolza.KYBall.HyperbolicPolarIntegral
