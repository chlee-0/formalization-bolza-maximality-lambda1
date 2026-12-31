/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestContinuousWeight
import Bolza.SpectralTrace.EigenfunctionMultiplierCayleyMeasure
import Bolza.SpectralTrace.EigenfunctionMultiplierDisk
import Bolza.SpectralTrace.EigenfunctionMultiplierPolarIntegral

noncomputable section

namespace Bolza.SpectralTrace.EigenfunctionMultiplierIntegral

open Complex MeasureTheory Metric Set
open scoped UpperHalfPlane
open AbelDistanceSupport (distanceProfile distanceProfile_eq_zero)
open AbelTriangularHalfTest (triangular triangular_eq_zero)
open EigenfunctionMultiplierDisk EigenfunctionMultiplierCayleyMeasure
open EigenfunctionMultiplierPolarIntegral
open ThinPartCayleySchwarz
open Real

def radialWeight (c R t : ℝ) : ℂ :=
  ((4 / (1 - t ^ 2) ^ 2 : ℝ) : ℂ) * distanceProfile (triangular c R) (2 * Real.artanh t)

def diskIntegrand (c R : ℝ) (z : ℍ) (f : ℍ → ℂ) (u : ℂ) : ℂ :=
  WPDiskMeanValue.density u • (distanceProfile (triangular c R) (dist z (fromDisk z u)) * f (fromDisk z u))

set_option profiler true in
theorem diskIntegrand_integrable {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (z : ℍ) {f : ℍ → ℂ} (hf : Continuous f) :
    IntegrableOn (diskIntegrand c R z f) (ball 0 1) := by
  let F : ℍ → ℂ := fun w => distanceProfile (triangular c R) (dist z w) * f w
  have hF : Integrable F (volume : Measure ℍ) :=
    AbelHalfTestContinuousWeight.integrable_mul (c := c) (R := R) hc hR z (f := f) hf
  change IntegrableOn (fun u : ℂ => WPDiskMeanValue.density u • F (fromDisk z u))
    (ball 0 1) (volume : Measure ℂ)
  exact integrableOn_cayley (F := F) z hF

theorem integral_disk {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (z : ℍ) {f : ℍ → ℂ} (hf : Continuous f) :
    (∫ w : ℍ, distanceProfile (triangular c R) (dist z w) * f w) =
      ∫ u in ball 0 1, diskIntegrand c R z f u := by
  let F : ℍ → ℂ := fun w => distanceProfile (triangular c R) (dist z w) * f w
  have hF : Integrable F (volume : Measure ℍ) :=
    AbelHalfTestContinuousWeight.integrable_mul (c := c) (R := R) hc hR z (f := f) hf
  change (∫ w : ℍ, F w) = ∫ u in ball (0 : ℂ) 1, WPDiskMeanValue.density u • F (fromDisk z u)
  exact integral_cayley (F := F) z hF

theorem angular_interval (F : ℂ → ℂ) (t : ℝ) :
    (∫ θ in -π..π, F (circleMap 0 t θ)) = (2 * π) • circleAverage F 0 t := by
  have hp : Function.Periodic (fun θ => F (circleMap 0 t θ)) (2 * π) :=
    fun θ => congrArg F (periodic_circleMap 0 t θ)
  have hshift := hp.intervalIntegral_add_eq (-π) 0
  have hend : -π + 2 * π = π := by ring
  simp only [hend, zero_add] at hshift
  rw [hshift, circleAverage_def, smul_smul,
    mul_inv_cancel₀ (by positivity : (2 * π : ℝ) ≠ 0), one_smul]

theorem circle_slice (c R : ℝ) (z : ℍ) (f : ℍ → ℂ)
    {t : ℝ} (ht : 0 < t) (ht1 : t < 1) (θ : ℝ) :
    diskIntegrand c R z f (circleMap 0 t θ) =
      radialWeight c R t * diskFunction z f (circleMap 0 t θ) := by
  have hn : ‖circleMap 0 t θ‖ = t := by rw [norm_circleMap_zero, abs_of_pos ht]
  simp only [diskIntegrand, WPDiskMeanValue.density, hn, radialWeight, diskFunction,
    Function.comp_apply, Complex.real_smul, fromDisk_dist z (hn.trans_lt ht1), mul_assoc] <;> rfl

theorem circle_slice_zero {c R : ℝ} (hR : 0 < R) (z : ℍ) (f : ℍ → ℂ)
    {t : ℝ} (ht : 0 < t) (hout : Real.tanh (R / 2) ≤ t) (θ : ℝ) :
    (ball (0 : ℂ) 1).indicator (diskIntegrand c R z f) (circleMap 0 t θ) = 0 := by
  have hn : ‖circleMap 0 t θ‖ = t := by rw [norm_circleMap_zero, abs_of_pos ht]
  by_cases ht1 : t < 1
  · have hnot : fromDisk z (circleMap 0 t θ) ∉ ball z R := by
      rw [WPDiskEmbedding.fromDisk_ball_iff z _ (hn.trans_lt ht1) R, hn]
      exact not_lt.mpr hout
    have hdist : R ≤ |dist z (fromDisk z (circleMap 0 t θ))| := by
      rw [abs_of_nonneg dist_nonneg, dist_comm]
      exact le_of_not_gt fun hb => hnot (mem_ball.mpr hb)
    rw [indicator_of_mem (mem_ball_zero_iff.mpr (hn.trans_lt ht1)), diskIntegrand,
      distanceProfile_eq_zero hR.le (fun _ hh => triangular_eq_zero hh) hdist, zero_mul, smul_zero]
  · exact indicator_of_notMem (fun h => ht1 (hn.symm.trans_lt (mem_ball_zero_iff.mp h))) _

set_option profiler true in
/-- Polar decomposition for the actual integrable, possibly singular triangular kernel. -/
theorem integral_radial {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (z : ℍ) {f : ℍ → ℂ} (hf : Continuous f) :
    (∫ w : ℍ, distanceProfile (triangular c R) (dist z w) * f w) =
      ∫ t in Ioo (0 : ℝ) (Real.tanh (R / 2)),
        t • (radialWeight c R t * ((2 * π) • circleAverage (diskFunction z f) 0 t)) := by
  rw [integral_disk hc hR z hf, ← integral_indicator measurableSet_ball]
  have hi := (integrable_indicator_iff measurableSet_ball).mpr (diskIntegrand_integrable hc hR z hf)
  refine integral_of_angular_slices hi ?_ ?_
  · intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 := ht.2.trans (Real.tanh_lt_one _)
    have hθ : ∀ θ, (ball (0 : ℂ) 1).indicator (diskIntegrand c R z f) (circleMap 0 t θ) =
        radialWeight c R t * diskFunction z f (circleMap 0 t θ) := by
      intro θ
      rw [indicator_of_mem (mem_ball_zero_iff.mpr (by rwa [norm_circleMap_zero, abs_of_pos ht0])),
        circle_slice c R z f ht0 ht1]
    simp only [hθ, intervalIntegral.integral_const_mul, angular_interval]
  · intro t ht hcut
    simp only [circle_slice_zero hR z f ht hcut, intervalIntegral.integral_zero]

end Bolza.SpectralTrace.EigenfunctionMultiplierIntegral
