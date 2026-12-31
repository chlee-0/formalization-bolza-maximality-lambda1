/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.CurveTopology
import Bolza.KYBall.DiskTransferConstants
import Bolza.KYBall.EigenMaximumEstimate
import Bolza.KYBall.EigenMaximumNativeParity
import Bolza.KYBall.FirstEigenRepresentative
import Bolza.KYBall.FirstEnclosureClose
import Bolza.KYBall.NativeMarkedTrialUpper
import Bolza.KYBall.NativeMaximumDisk

noncomputable section

namespace Bolza.KYBall.NativeEigenMaximum

open GluedCurve MeasureTheory Real Set
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open BolzaSpectralInput (nativeVolume eigenspace lambdaB)
open RadialCoordinates
open SpectralTrace.EigenfunctionMultiplierDisk (upperCoordinates)

/-- Oddness under the lift of the sphere antipodal map, in the native eigenspace. -/
def AntipodalOddOnFirst (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint) : Prop :=
  ∀ v : Lp ℝ 2 (nativeVolume G), v ∈ eigenspace G A →
    (fun p => v (Antipodal.antipodal p)) =ᵐ[nativeVolume G] fun p => -v p

private theorem at_maximum (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    {u : Space → ℝ} (hu : MemLp u 2 (nativeVolume G)) (z : ℍ)
    (hsmooth : ContDiffOn ℝ 2 (upperCoordinates (fun w => (u (G.projection w) : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet)
    (hΔ : ∀ w, HyperbolicRadialFlux.laplacian (u ∘ G.projection) w =
      lambdaB G A * u (G.projection w))
    (hm : ∀ p, u p ≤ u (G.projection z)) (hm₀ : 0 ≤ u (G.projection z))
    (hmass : (∫ p, (max (u p) 0)^2 ∂nativeVolume G) = 1 / 2) :
    π * u (G.projection z)^2 / 3 ≤ 1 / 2 := by
  obtain ⟨a, ha, hca⟩ :=
    EigenMaximumEstimate.exists_cutoff DiskTransferConstants.cosh_one_gt_three_halves
  let f := u ∘ G.projection
  have hf : Continuous f := HyperbolicRadialFlux.function_continuous hsmooth
  refine EigenMaximumEstimate.maximum_sq_le_of_radial_mass hm₀ ha.1.le hca
    (circleMean_zero z f) (circleMean_continuous hf)
    (fun r _ =>
      (HyperbolicRadialFlux.circleMean_differentiableAt z (f := f) hsmooth r).differentiableWithinAt)
    ?_ ?_
  · intro r hr
    apply EigenMaximumEstimate.deriv_bound_of_flux_le hr.1 hm₀
      ((NativeMarkedTrialUpper.first_upper G A).trans (by norm_num))
    rw [HyperbolicRadialFlux.radial_mean_identity z (f := f) hsmooth hr.1]
    exact NativeMaximumDisk.laplacian_disk_le hf (fun w => hm (G.projection w))
      (FirstEnclosureClose.first_pos G A).le hΔ hr.1.le
  · rw [← hmass]
    exact NativeMaximumDisk.radial_mass_le G (DiskEmbedding.bolza_injRadiusAtLeastOne G)
      z hu hf ha.1.le ha.2.le

private theorem projection_surjective (G : Geometry) : Function.Surjective G.projection := by
  intro p
  obtain ⟨q, rfl⟩ := G.quotient.surjective p
  exact ⟨q.out, (G.projection_eq q.out).symm.trans (congrArg G.quotient (Quotient.out_eq q))⟩

/-- The KY maximum bound for the smooth native representative of a unit first eigenvector. -/
theorem exists_maximum (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hodd : AntipodalOddOnFirst G A) {v : Lp ℝ 2 (nativeVolume G)}
    (hv : v ∈ eigenspace G A) (hvunit : ‖v‖ = 1) :
    ∃ u : Space → ℝ, Continuous u ∧ u =ᵐ[nativeVolume G] (v : Space → ℝ) ∧
      ∃ p : Space, (∀ q, u q ≤ u p) ∧ π * u p ^ 2 / 3 ≤ 1 / 2 ∧
        ∀ q, π * u q ^ 2 / 3 ≤ 1 / 2 := by
  obtain ⟨u, hu, huAE, hs, hΔ⟩ := FirstEigenRepresentative.exists_representative G A hv
  have huLp : MemLp u 2 (nativeVolume G) := (Lp.memLp v).ae_eq huAE.symm
  have huNorm : (∫ p, u p ^ 2 ∂nativeVolume G) = 1 := by
    calc
      _ = ∫ p, v p ^ 2 ∂nativeVolume G := integral_congr_ae (huAE.fun_comp (fun y : ℝ => y ^ 2))
      _ = ‖v‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
        apply integral_congr_ae
        filter_upwards with p
        rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
      _ = 1 := by rw [hvunit, one_pow]
  have hmp := EigenMaximumNativeParity.antipodal_preserving G A
  have hoddAE : (fun p => u (Antipodal.antipodal p)) =ᵐ[nativeVolume G] (fun p => -u p) :=
    (hmp.quasiMeasurePreserving.ae_eq_comp huAE).trans
      ((hodd v hv).trans (huAE.symm.fun_comp Neg.neg))
  have hoddPoint : (fun p => u (Antipodal.antipodal p)) = fun p => -u p :=
    FirstEigenRepresentative.eq_of_ae_eq G (hu.comp Antipodal.antipodal.continuous) hu.neg hoddAE
  have hmass := EigenMaximumNativeParity.positive_mass_eq_half G A huLp hoddAE huNorm
  letI : CompactSpace Space := CurveTopology.compact_space
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn
    (show (univ : Set Space).Nonempty from ⟨G.projection UpperHalfPlane.I, mem_univ _⟩) hu.continuousOn
  have hmax (q : Space) : u q ≤ u p := hp (mem_univ q)
  have hanti (q : Space) : -u q ≤ u p := by
    have h := hmax (Antipodal.antipodal q)
    rw [congrFun hoddPoint q] at h
    exact h
  have hnonneg : 0 ≤ u p := by linarith [hanti p]
  have h1 : π * u p ^ 2 / 3 ≤ 1 / 2 := by
    obtain ⟨z, rfl⟩ := projection_surjective G p
    have hss : ContDiffOn ℝ 2 (upperCoordinates (fun w => (u (G.projection w) : ℂ)))
        UpperHalfPlane.upperHalfPlaneSet :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hs).of_le (by simp)
    refine at_maximum G A huLp z hss (fun w => ?_) hmax hnonneg hmass
    simpa only [HyperbolicRadialFlux.laplacian, Function.comp_apply, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] using congrArg Complex.re (hΔ w)
  refine ⟨u, hu, huAE, p, hmax, h1, fun q => ?_⟩
  have hsquares := (sq_le_sq₀ (abs_nonneg (u q)) hnonneg).mpr (abs_le.mpr
    ⟨by linarith [hanti q], hmax q⟩)
  rw [sq_abs] at hsquares
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsquares Real.pi_pos.le)
    (by norm_num)).trans h1

end Bolza.KYBall.NativeEigenMaximum

#print axioms Bolza.KYBall.NativeEigenMaximum.exists_maximum
