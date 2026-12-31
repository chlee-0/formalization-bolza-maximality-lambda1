/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EllipticOrbitalJacobian
import Bolza.SpectralTrace.EigenfunctionMultiplierCayleyMeasure
import Bolza.SpectralTrace.EigenfunctionMultiplierPolarIntegral
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.Ring

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbitalPolar

open Complex MeasureTheory Metric Set
open scoped UpperHalfPlane
open ThinPartCayleySchwarz EigenfunctionMultiplierCayleyMeasure
open EigenfunctionMultiplierPolarIntegral EllipticOrbitalJacobian

def radial (p : ℍ) (a : ℝ) (f : ℝ → ℝ) (z : ℍ) : ℂ :=
  (f (a * Real.sinh (dist z p) ^ 2) : ℂ)

theorem radial_integrable (p : ℍ) {a B : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hs : ∀ w, B < w → f w = 0) :
    Integrable (radial p a f) := by
  have hc : Continuous (radial p a f) := by
    unfold radial
    apply Complex.continuous_ofReal.comp
    have harg : Continuous (fun z : ℍ => a * Real.sinh (dist z p) ^ 2) :=
      continuous_const.mul ((Real.continuous_sinh.comp (continuous_id.dist continuous_const)).pow 2)
    exact hf.comp_continuous harg (fun z => mul_nonneg ha.le (sq_nonneg _))
  apply hc.integrable_of_hasCompactSupport
  let R := Real.arsinh (Real.sqrt (max B 0 / a))
  apply HasCompactSupport.intro' (isCompact_closedBall p R) isClosed_closedBall
  intro z hz
  have hr : R < dist z p := lt_of_not_ge (fun h => hz (mem_closedBall.mpr h))
  have hh : Real.sqrt (max B 0 / a) < Real.sinh (dist z p) := by
    have := Real.sinh_lt_sinh.mpr hr
    simpa only [R, Real.sinh_arsinh] using this
  have hp := (sq_lt_sq₀ (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hh.le)).2 hh
  rw [Real.sq_sqrt (div_nonneg (le_max_right B 0) ha.le), div_lt_iff₀ ha] at hp
  simp [radial, hs _ ((le_max_left B 0).trans_lt (by simpa [mul_comm] using hp))]

private theorem slice_value (p : ℍ) (a : ℝ) (f : ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (θ : ℝ) :
    (ball (0 : ℂ) 1).indicator (fun u => WPDiskMeanValue.density u • radial p a f (fromDisk p u))
        (circleMap 0 t θ) =
      ((4 / (1 - t ^ 2) ^ 2) * f (radialArg a t) : ℝ) := by
  have hn : ‖circleMap 0 t θ‖ = t := by rw [norm_circleMap_zero, abs_of_pos ht.1]
  have hu : ‖circleMap 0 t θ‖ < 1 := hn.trans_lt ht.2
  rw [indicator_of_mem (mem_ball_zero_iff.mpr hu)]
  have harg := radialArg_tanh a (dist (fromDisk p (circleMap 0 t θ)) p)
  rw [← toDisk_norm, WPDiskEmbedding.toDisk_fromDisk p _ hu, hn] at harg
  simp only [radial, WPDiskMeanValue.density, hn, ← harg, Complex.real_smul, Complex.ofReal_mul]

/-- Polar integration of the radial function and the substitution to the point-pair argument. -/
theorem integral_radial_arg (p : ℍ) {a B : ℝ} (ha : 0 < a)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Ici 0)) (hs : ∀ w, B < w → f w = 0) :
    (∫ z : ℍ, radial p a f z) =
      (((Real.pi / Real.sqrt a) * ∫ w in Ioi (0 : ℝ), f w / Real.sqrt (w + a) : ℝ) : ℂ) := by
  have hi := radial_integrable p ha hf hs
  rw [integral_cayley p hi, ← integral_indicator measurableSet_ball]
  have hI := (integrable_indicator_iff measurableSet_ball).mpr (integrableOn_cayley p hi)
  rw [integral_of_angular_slices (s := 1) (A := fun t =>
    (((2 * Real.pi) * ((4 / (1 - t ^ 2) ^ 2) * f (radialArg a t))) : ℝ)) hI]
  · rw [← radial_substitute ha f, ← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [Complex.real_smul, ← Complex.ofReal_mul]
    congr 1
    ring
  · intro t ht
    simp only [slice_value p a f ht]
    rw [intervalIntegral.integral_const, Complex.real_smul]
    push_cast
    ring
  · intro t ht hout
    have hθ (θ : ℝ) : circleMap (0 : ℂ) t θ ∉ ball 0 1 := by
      rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos ht]
      exact not_lt.mpr hout
    have hz : ∀ θ, (ball (0 : ℂ) 1).indicator
        (fun u => WPDiskMeanValue.density u • radial p a f (fromDisk p u)) (circleMap 0 t θ) = 0 :=
      fun θ => indicator_of_notMem (hθ θ) _
    simp only [hz, intervalIntegral.integral_zero]

end Bolza.SpectralTrace.EllipticOrbitalPolar
