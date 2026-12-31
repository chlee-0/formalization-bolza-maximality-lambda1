/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenfunctionMultiplierAverage
import Bolza.SpectralTrace.EigenfunctionMultiplierDisk
import Bolza.SpectralTrace.EllipticOrbitalJacobian
import Bolza.ThinPartCollarIntegrals

noncomputable section

namespace Bolza.KYBall.RadialCoordinates

open Complex MeasureTheory Metric Real Set
open scoped UpperHalfPlane
open SpectralTrace.EigenfunctionMultiplierDisk (diskFunction upperCoordinates)
open ThinPartCayleySchwarz (fromDisk)

def diskRadius (r : ℝ) : ℝ := Real.tanh (r / 2)

def diskRadiusDeriv (r : ℝ) : ℝ := 1 / Real.cosh (r / 2) ^ 2 / 2

theorem radius_zero : diskRadius 0 = 0 := by simp [diskRadius]

theorem radius_mono : Monotone diskRadius :=
  fun a b hab => le_of_not_gt fun h =>
    (not_lt_of_ge (show a / 2 ≤ b / 2 by linarith))
      ((WPDiskEmbedding.tanh_lt_tanh_iff (b / 2) (a / 2)).1 h)

theorem radius_pos {r : ℝ} (hr : 0 < r) : 0 < diskRadius r := by
  simpa only [Real.tanh_zero, diskRadius] using
    (WPDiskEmbedding.tanh_lt_tanh_iff 0 (r / 2)).2 (by positivity)

theorem abs_radius_lt_one (r : ℝ) : |diskRadius r| < 1 := by
  rw [abs_lt]
  refine ⟨?_, Real.tanh_lt_one _⟩
  have h := Real.tanh_lt_one (-(r / 2))
  rw [Real.tanh_neg] at h
  linarith [show diskRadius r = Real.tanh (r / 2) from rfl]

theorem hasDerivAt_radius (r : ℝ) : HasDerivAt diskRadius (diskRadiusDeriv r) r := by
  have hhalf : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) r :=
    (hasDerivAt_id r).div_const (2 : ℝ)
  change HasDerivAt (fun t : ℝ => Real.tanh (t / 2))
    ((1 / Real.cosh (r / 2) ^ 2) / 2) r
  simpa only [Function.comp_def, div_eq_mul_inv, one_mul] using
    (ThinPartCollarIntegrals.tanh_derivative (r / 2)).comp r hhalf

theorem continuous_radius : Continuous diskRadius :=
  continuous_iff_continuousAt.2 fun r => (hasDerivAt_radius r).continuousAt

theorem continuous_radiusDeriv : Continuous diskRadiusDeriv :=
  (ThinPartCollarIntegrals.sech_continuous.comp (continuous_id.div_const 2)).div_const 2

theorem radius_jacobian (r : ℝ) :
    (4 / (1 - diskRadius r ^ 2) ^ 2) * diskRadius r * diskRadiusDeriv r = Real.sinh r := by
  have h := ThinPartCollarIntegrals.tanh_square (r / 2)
  have hd : 1 - diskRadius r ^ 2 = 1 / Real.cosh (r / 2) ^ 2 := by
    dsimp [diskRadius]
    linarith
  rw [SpectralTrace.EllipticOrbitalJacobian.disk_radius r]
  change _ = 2 * diskRadius r / (1 - diskRadius r ^ 2)
  rw [hd]
  unfold diskRadiusDeriv
  field_simp [(Real.cosh_pos (r / 2)).ne'] <;> ring

theorem radius_flux_factor (r : ℝ) :
    Real.sinh r * diskRadiusDeriv r = diskRadius r := by
  have hs : Real.sinh r = 2 * Real.sinh (r / 2) * Real.cosh (r / 2) := by
    conv_lhs => rw [show r = 2 * (r / 2) by ring, Real.sinh_two_mul]
  rw [hs]
  unfold diskRadiusDeriv diskRadius
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [(Real.cosh_pos (r / 2)).ne'] <;> ring

def circleMean (z : ℍ) (f : ℍ → ℝ) (r : ℝ) : ℝ :=
  circleAverage (f ∘ fromDisk z) 0 (diskRadius r)

theorem circleMean_zero (z : ℍ) (f : ℍ → ℝ) : circleMean z f 0 = f z := by
  rw [circleMean, radius_zero, circleAverage_zero, Function.comp_apply,
    ThinPartCayleySchwarz.fromDisk_zero]

theorem circleMean_continuous {z : ℍ} {f : ℍ → ℝ} (hf : Continuous f) {R : ℝ} :
    ContinuousOn (circleMean z f) (Icc 0 R) := by
  have hcoord := hf.comp_continuousOn (fun u hu =>
    (WPDiskVolume.fromDisk_real_analyticAt z u (mem_ball_zero_iff.1 hu)).continuousAt.continuousWithinAt :
      ContinuousOn (fromDisk z) (ball (0 : ℂ) 1))
  have hmean : ContinuousOn (circleAverage (f ∘ fromDisk z) 0) (Icc 0 (diskRadius R)) := by
    refine (hcoord.mono (fun u hu => ?_)).circleAverage fun _ ht => ht.1
    change ‖u - 0‖ ∈ Icc 0 (diskRadius R) at hu
    exact mem_ball_zero_iff.2 ((by simpa only [sub_zero] using hu.2 : ‖u‖ ≤ diskRadius R).trans_lt
      (Real.tanh_lt_one _))
  exact hmean.comp continuous_radius.continuousOn fun r hr =>
    ⟨by simpa only [radius_zero] using radius_mono hr.1, radius_mono hr.2⟩

end Bolza.KYBall.RadialCoordinates
