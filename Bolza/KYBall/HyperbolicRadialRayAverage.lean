/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.RadialCoordinates
import Bolza.ThinPartFermiCovering

/-! The derivative of the hyperbolic circular mean is the average
of the derivatives along its radial rays. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.HyperbolicRadialRayAverage

open Complex MeasureTheory Metric Real Set
open scoped ContDiff UpperHalfPlane
open RadialCoordinates (diskRadius abs_radius_lt_one circleMean)
open SpectralTrace.EigenfunctionMultiplierAverage (joint_contDiff)
open SpectralTrace.EigenfunctionMultiplierDisk
  (diskFunction upperCoordinates diskFunction_contDiffOn)
open ThinPartCayleySchwarz (fromDisk)

def ray (z : ℍ) (θ r : ℝ) : ℍ := fromDisk z (circleMap 0 (diskRadius r) θ)

private theorem rayValue_contDiff (z : ℍ) {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ 1 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ => f (ray z p.2 p.1)) := by
  let F := diskFunction z (fun w => (f w : ℂ))
  have hF : ContDiffOn ℝ 1 F (ball 0 1) := diskFunction_contDiffOn z hf
  have hJ := joint_contDiff hF
  have hU : IsOpen (Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have ht : ContDiff ℝ 1 Real.tanh := ThinPartFermiCovering.tanh_analytic.of_le (by simp)
  have hR : ContDiff ℝ 1 diskRadius :=
    ht.comp (contDiff_id.div contDiff_const (fun _ => two_ne_zero))
  let P : (ℝ × ℝ) → (ℝ × ℝ) := fun p => (diskRadius p.1, p.2)
  have hP : ContDiff ℝ 1 P := (hR.comp contDiff_fst).prodMk contDiff_snd
  apply contDiff_iff_contDiffAt.mpr
  intro p
  have hp : P p ∈ Ioo (-1 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    ⟨abs_lt.mp (abs_radius_lt_one p.1), mem_univ p.2⟩
  have h := (hJ.contDiffAt (hU.mem_nhds hp)).comp p hP.contDiffAt
  have hRe := (Complex.reCLM.contDiff.contDiffAt).comp p h
  change ContDiffAt ℝ 1 (fun q : ℝ × ℝ => ((f (ray z q.2 q.1) : ℂ)).re) p at hRe
  simpa only [Complex.ofReal_re] using hRe

/-- For a C¹ lifted function, the angular integral of the ray
derivatives differentiates the circular mean. -/
theorem circleMean_deriv_eq_ray_average (z : ℍ) {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ 1 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) (r : ℝ) :
    deriv (circleMean z f) r =
      (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), deriv (fun s => f (ray z θ s)) r := by
  have hJ := rayValue_contDiff z hf
  have hC (θ : ℝ) (_ : θ ∈ uIcc 0 (2 * π)) :
      ContDiffAt ℝ 1 (fun p : ℝ × ℝ => f (ray z p.2 p.1)) (r, θ) := hJ.contDiffAt
  have hd (θ : ℝ) (hθ : θ ∈ uIcc 0 (2 * π)) :
      HasDerivAt (fun s => f (ray z θ s)) (deriv (fun s => f (ray z θ s)) r) r := by
    have hpath : ContDiffAt ℝ 1 (fun s : ℝ => (s, θ)) r :=
      (contDiff_id.prodMk contDiff_const).contDiffAt
    exact (((hC θ hθ).comp r hpath).differentiableAt one_ne_zero).hasDerivAt
  have h := TauCeti.hasDerivAt_intervalIntegral_of_contDiffAt hC hd
  have he : circleMean z f =
      fun s => (2 * π)⁻¹ • ∫ θ in (0 : ℝ)..(2 * π), f (ray z θ s) := rfl
  rw [he]
  exact (h.const_smul ((2 * π)⁻¹ : ℝ)).deriv

theorem weighted_circleMean_deriv_eq_ray_integral (z : ℍ) {f : ℍ → ℝ}
    (hf : ContDiffOn ℝ 1 (upperCoordinates (fun w => (f w : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet) (r : ℝ) :
    (2 * π * Real.sinh r) * deriv (circleMean z f) r =
      Real.sinh r * ∫ θ in (0 : ℝ)..(2 * π), deriv (fun s => f (ray z θ s)) r := by
  rw [circleMean_deriv_eq_ray_average z hf, smul_eq_mul]
  field_simp [Real.pi_ne_zero] <;> ring

end Bolza.KYBall.HyperbolicRadialRayAverage

#print axioms Bolza.KYBall.HyperbolicRadialRayAverage.circleMean_deriv_eq_ray_average
#print axioms Bolza.KYBall.HyperbolicRadialRayAverage.weighted_circleMean_deriv_eq_ray_integral
