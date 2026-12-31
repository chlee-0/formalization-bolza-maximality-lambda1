/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.EuclideanRadialFlux
import Bolza.KYBall.HyperbolicPolarIntegral
import Bolza.ThinPartFermiCovering
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

noncomputable section

namespace Bolza.KYBall.HyperbolicRadialFlux

open Complex InnerProductSpace Laplacian MeasureTheory Metric Real Set
open scoped UpperHalfPlane ContDiff
open RadialCoordinates
open SpectralTrace.EigenfunctionMultiplierAverage
open SpectralTrace.EigenfunctionMultiplierDisk
  (diskFunction upperCoordinates diskFunction_contDiffOn diskLaplacian diskLaplacian_pullback)
open TauCeti.UpperHalfPlane (hyperbolicLaplacian)
open ThinPartCayleySchwarz (fromDisk)

/-- The real strong Laplacian with the sign `−div grad`. -/
def laplacian (f : ℍ → ℝ) (w : ℍ) : ℝ :=
  (hyperbolicLaplacian (fun x => (f x : ℂ)) w).re

theorem function_continuous {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) : Continuous f := by
  simpa only [Function.comp_def, Complex.ofReal_re] using
    Complex.continuous_re.comp (SpectralTrace.EigenfunctionMultiplierDisk.continuous_of_coordinates hf)

private theorem complex_laplacian_continuous {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet) :
    Continuous (hyperbolicLaplacian f) := by
  have hΔ := (hf.continuousOn_laplacian UpperHalfPlane.isOpen_upperHalfPlaneSet).comp_continuous
    UpperHalfPlane.continuous_coe (fun w => w.im_pos)
  have hproduct := ((Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).pow 2).neg.mul hΔ
  refine hproduct.congr (fun w => ?_)
  change -((w.im : ℂ) ^ 2) * Δ (upperCoordinates f) (w : ℂ) = hyperbolicLaplacian f w
  exact (TauCeti.UpperHalfPlane.hyperbolicLaplacian_apply f w).symm

theorem laplacian_continuous {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) : Continuous (laplacian f) :=
  Complex.continuous_re.comp (complex_laplacian_continuous hf)

private theorem disk_radius_mem (r : ℝ) : diskRadius r ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (abs_radius_lt_one r)

private theorem circleMean_eq_re (z : ℍ) {f : ℍ → ℝ} {n : ℕ∞ω}
    (hf : ContDiffOn ℝ n (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) (r : ℝ) :
    circleMean z f r =
      (circleAverage (diskFunction z (fun w => (f w : ℂ))) 0 (diskRadius r)).re := by
  have hF := diskFunction_contDiffOn z hf
  have hi : CircleIntegrable (diskFunction z (fun w => (f w : ℂ))) 0 (diskRadius r) :=
    (hF.continuousOn.comp (continuous_circleMap _ _).continuousOn
      (fun θ _ => circle_mem_disk (disk_radius_mem r) θ)).intervalIntegrable_of_Icc (μ := volume) (by positivity)
  have hcomp : Complex.reCLM ∘ diskFunction z (fun w => (f w : ℂ)) = f ∘ fromDisk z := by
    funext u
    change ((f (fromDisk z u) : ℂ)).re = f (fromDisk z u)
    exact Complex.ofReal_re _
  have h := Complex.reCLM.circleAverage_comp_comm hi
  rw [hcomp] at h
  simpa only [circleMean, Complex.reCLM_apply] using h

/-- One derivative of the lifted function suffices for a continuous radial flux. -/
theorem circleMean_contDiff (z : ℍ) {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ 1 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) : ContDiff ℝ 1 (circleMean z f) := by
  have he : circleMean z f = fun t =>
      (circleAverage (diskFunction z (fun w => (f w : ℂ))) 0 (diskRadius t)).re :=
    funext (circleMean_eq_re z hf)
  rw [he]
  have ht : ContDiff ℝ 1 Real.tanh := ThinPartFermiCovering.tanh_analytic.of_le (by simp)
  have hR : ContDiff ℝ 1 diskRadius :=
    ht.comp (contDiff_id.div contDiff_const (fun _ => two_ne_zero))
  have hMean := circleAverage_contDiffOn_coe (n := 1) (diskFunction_contDiffOn z hf)
  exact contDiff_iff_contDiffAt.2 fun r =>
    Complex.reCLM.contDiff.contDiffAt.comp r
      ((hMean.contDiffAt (isOpen_Ioo.mem_nhds (disk_radius_mem r))).comp r hR.contDiffAt)

theorem circleMean_deriv_continuous (z : ℍ) {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ 1 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) : Continuous (deriv (circleMean z f)) :=
  (circleMean_contDiff z hf).continuous_deriv_one

private theorem circleMean_hasDerivAt (z : ℍ) {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) (r : ℝ) :
    HasDerivAt (circleMean z f)
      (diskRadiusDeriv r *
        (deriv (circleAverage (diskFunction z (fun w => (f w : ℂ))) 0) (diskRadius r)).re) r := by
  have h := circleAverage_contDiffOn (diskFunction_contDiffOn z hf)
  have hd := ((h.contDiffAt (isOpen_Ioo.mem_nhds (disk_radius_mem r))).differentiableAt
    (by norm_num)).hasDerivAt.scomp r (hasDerivAt_radius r)
  have he : circleMean z f = fun t =>
      (circleAverage (diskFunction z (fun w => (f w : ℂ))) 0 (diskRadius t)).re :=
    funext (circleMean_eq_re z hf)
  rw [he]
  simpa only [Function.comp_def, Complex.reCLM_apply,
    Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    using Complex.reCLM.hasFDerivAt.comp_hasDerivAt r hd

theorem circleMean_differentiableAt (z : ℍ) {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) (r : ℝ) :
    DifferentiableAt ℝ (circleMean z f) r :=
  (circleMean_hasDerivAt z hf r).differentiableAt

private theorem complex_integral_laplacian (z : ℍ) {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet) (r : ℝ) :
    (∫ w in ball z r, hyperbolicLaplacian f w) =
      -∫ u in ball (0 : ℂ) (diskRadius r), Δ (diskFunction z f) u := by
  rw [HyperbolicPolarIntegral.integral_cayley z r
    (HyperbolicPolarIntegral.integrable_closedDisk (complex_laplacian_continuous hf) z r),
    ← integral_neg]
  apply setIntegral_congr_fun measurableSet_ball
  intro u hu
  have hu' : ‖u‖ < 1 := (mem_ball_zero_iff.mp hu).trans (Real.tanh_lt_one _)
  have hp : 0 < WPDiskMeanValue.density u := by
    unfold WPDiskMeanValue.density
    have hsq : ‖u‖ ^ 2 < 1 := by
      simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg u) zero_le_one).2 hu'
    exact div_pos (by norm_num) (sq_pos_of_ne_zero (sub_pos.mpr hsq).ne')
  change WPDiskMeanValue.density u • hyperbolicLaplacian f (fromDisk z u) =
    -Δ (diskFunction z f) u
  rw [← diskLaplacian_pullback z hf hu', diskLaplacian, smul_smul,
    mul_neg, mul_inv_cancel₀ hp.ne', neg_one_smul]

/-- The signed divergence identity at hyperbolic radius `r`. -/
theorem radial_mean_identity (z : ℍ) {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) {r : ℝ} (hr : 0 < r) :
    -(2 * π * Real.sinh r) * deriv (circleMean z f) r =
      ∫ w in ball z r, laplacian f w := by
  have hi := HyperbolicPolarIntegral.integrable_closedDisk (complex_laplacian_continuous hf) z r
  have hre := integral_re hi
  change (∫ w in ball z r, laplacian f w) =
      (∫ w in ball z r, hyperbolicLaplacian (fun x => (f x : ℂ)) w).re at hre
  rw [hre, complex_integral_laplacian z hf r,
    ← EuclideanRadialFlux.flux_eq_integral (diskFunction_contDiffOn z hf) (radius_pos hr)
      (Real.tanh_lt_one _), (circleMean_hasDerivAt z hf r).deriv]
  simp only [Complex.neg_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  calc
    _ = -(2 * π * (Real.sinh r * diskRadiusDeriv r)) *
        (deriv (circleAverage (diskFunction z (fun w => (f w : ℂ))) 0) (diskRadius r)).re := by ring
    _ = _ := by rw [radius_flux_factor]; ring

end Bolza.KYBall.HyperbolicRadialFlux

#print axioms Bolza.KYBall.HyperbolicRadialFlux.circleMean_contDiff
#print axioms Bolza.KYBall.HyperbolicRadialFlux.circleMean_deriv_continuous
