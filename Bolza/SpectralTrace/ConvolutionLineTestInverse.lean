/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.ConvolutionLineTestContinuous
import Bolza.SpectralTrace.ConvolutionLineTestHalf
import Bolza.SpectralTrace.ConvolutionLineTestInjective
import Bolza.SpectralTrace.ConvolutionLineTestSmooth
import Bolza.SpectralTrace.SigmaCapClassesRadial
import Bolza.SpectralTrace.SigmaCapClassesSupport

/-! Identify the cap's self-convolution with the inverse of the cubic line test. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ConvolutionLineTestInverse

open MeasureTheory Set
open scoped UpperHalfPlane
open AbelInversionBasic (abel phi)
open AbelInversionTest (pointPairArg pointPairArg_nonneg testQ testQ_contDiffOn
  testQ_pointPairArg testQ_eq_zero_of_lt)
open AbelDistanceSupport (distanceProfile)
open ConvolutionLineTest
open ConvolutionLineTestSmooth (lineTest_contDiff)
open ConvolutionLineTestChart
open ConvolutionLineTestInjective
open SigmaCapClassesProfile
open TheoryFirst.CompactConvolution (convolution)

private theorem vertical_pair (t s : ℝ) :
    pointPairArg (dist (horocycle 0 t) (horocycle 0 s)) = pointPairArg (s-t) := by
  rw [pointPairArg_dist, argument_horocycle, horocycle_im, Real.log_exp]
  simp [shifted, horocycle_re, SphericalTransformData.abelArgument, pointPairArg]

private theorem abs_eq_of_pointPairArg_eq {s t : ℝ} (h : pointPairArg s = pointPairArg t) :
    |s| = |t| := by
  have h' : Real.cosh s = Real.cosh t := by unfold pointPairArg at h; linarith
  exact le_antisymm (Real.cosh_le_cosh.mp h'.le) (Real.cosh_le_cosh.mp h'.ge)

private theorem vertical_isometry : Isometry (horocycle 0) := by
  apply Isometry.of_dist_eq
  intro t s
  rw [Real.dist_eq, abs_sub_comm]
  simpa only [abs_of_nonneg dist_nonneg] using abs_eq_of_pointPairArg_eq (vertical_pair t s)

private theorem vertical_zero : horocycle 0 0 = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext_re_im
  · simp [horocycle_re]
  · simp [horocycle_im]

private theorem k₂_abs (t : ℝ) : k₂ |t| = k₂ t := by
  simp only [k₂, abs_abs]

private def K (u : ℝ) : ℝ := (k₂ (Real.arcosh (1+u/2))).re

private theorem K_pointPairArg (s : ℝ) : K (pointPairArg s) = (k₂ s).re := by
  have h : 1+pointPairArg s/2 = Real.cosh |s| := by
    rw [Real.cosh_abs, pointPairArg]
    ring
  rw [K, h, Real.arcosh_cosh (abs_nonneg _), k₂_abs]

private theorem k₂_continuous : Continuous k₂ := by
  have h (s : ℝ) : convolution volume halfProfile UpperHalfPlane.I (horocycle 0 s) = k₂ s := by
    rw [SigmaCapClassesRadial.convolution_radial, ← vertical_zero]
    simpa only [Real.dist_eq, zero_sub, abs_neg, k₂_abs] using
      congrArg k₂ (vertical_isometry.dist_eq 0 s)
  have hc : Continuous (fun s =>
      convolution volume halfProfile UpperHalfPlane.I (horocycle 0 s)) :=
    ConvolutionLineTestContinuous.continuous_convolution.comp vertical_isometry.continuous
  simpa only [h] using hc

private theorem K_continuous : ContinuousOn K (Ici 0) := by
  have h : ContinuousOn (fun u : ℝ => Real.arcosh (1+u/2)) (Ici 0) :=
    Real.continuousOn_arcosh.comp (by fun_prop) (fun u hu => by
      change 1 ≤ 1+u/2
      linarith [mem_Ici.mp hu])
  exact Complex.continuous_re.comp_continuousOn (k₂_continuous.comp_continuousOn h)

private theorem K_cut {u : ℝ} (hu : pointPairArg (6/5) < u) : K u = 0 := by
  let s := Real.arcosh (1+u/2)
  have hs : pointPairArg s = u := pointPairArg_surjective ((pointPairArg_nonneg _).trans hu.le)
  have hcosh : Real.cosh (6/5) < Real.cosh s := by
    rw [← hs] at hu
    unfold pointPairArg at hu
    linarith
  have hcut : (6/5 : ℝ) < |s| := by
    simpa only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6/5)] using Real.cosh_lt_cosh.mp hcosh
  change (k₂ s).re = 0
  rw [SigmaCapClassesSupport.k₂_cut hcut, Complex.zero_re]

private theorem k₂_real (s : ℝ) : ((k₂ s).re : ℂ) = k₂ s := by
  unfold k₂ TheoryFirst.CompactConvolution.convolution halfProfile distanceProfile
  simp only [← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_re]

private theorem horocycle_abel (s : ℝ) :
    ConvolutionLineTestHorocycle.horocycleTransform
      (convolution volume halfProfile UpperHalfPlane.I) s = (abel K (pointPairArg s) : ℂ) := by
  have hx (x : ℝ) :
      convolution volume halfProfile UpperHalfPlane.I (horocycle x s) =
        (K (x^2+pointPairArg s) : ℂ) := by
    have harg : pointPairArg (dist UpperHalfPlane.I (horocycle x s)) = x^2+pointPairArg s := by
      rw [pointPairArg_dist, argument_at_I] <;> rfl
    rw [SigmaCapClassesRadial.convolution_radial, ← harg, K_pointPairArg, k₂_real]
  simp only [ConvolutionLineTestHorocycle.horocycleTransform, hx, integral_complex_ofReal,
    AbelInversionHorocycle.integral_sq_eq_abel]

private theorem K_eq_inverse : EqOn K (phi (testQ lineTest)) (Ici 0) := by
  have hQ := testQ_contDiffOn lineTest_even lineTest_contDiff
  have hcut : ∀ u, pointPairArg (6/5) < u → testQ lineTest u = 0 :=
    fun _ hu => testQ_eq_zero_of_lt (fun _ hs => lineTest_eq_zero hs) hu
  refine abel_inj K_continuous (continuousOn_phi hQ hcut) (fun _ => K_cut)
    (fun _ hu => AbelInversionPrimitive.phi_eq_zero_of_le hcut hu.le) ?_
  intro u hu
  let s := Real.arcosh (1+u/2)
  have hs : pointPairArg s = u := pointPairArg_surjective hu
  have h := (horocycle_abel s).symm.trans (ConvolutionLineTestHalf.horocycle_k₂ s)
  have hK : abel K (pointPairArg s) = lineTest s := Complex.ofReal_injective h
  rw [← hs, hK, AbelInversion.abel_phi hQ hcut (pointPairArg_nonneg s),
    testQ_pointPairArg lineTest_even]

theorem k₂_eq_distanceProfile (t : ℝ) : k₂ t = distanceProfile lineTest t := by
  rw [← k₂_real t, ← K_pointPairArg, K_eq_inverse (pointPairArg_nonneg t)] <;> rfl

end Bolza.SpectralTrace.ConvolutionLineTestInverse
