/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.NativeDiskTransfer
import Bolza.KYBall.HyperbolicSphereNull
import Bolza.KYBall.WeakRadialCutoff

/-! The native disk estimate from the weak equations for annular tests. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeAnnularTransfer

open GluedCurve MeasureTheory Metric Real Set
open scoped ContDiff UpperHalfPlane
open RadialCoordinates (circleMean)
open SpectralTrace.EigenfunctionMultiplierDisk (upperCoordinates)
open WPNativeBolzaEvaluation (Geometry)
open DiskEmbedding (injRadiusAtLeastOne)
open NativeDiskTransfer (nativeL2)

private abbrev nativeVolume (G : Geometry) : Measure Space :=
  LocalMaximalityCurveDensityTransport.sourceVolume
    G.metric G.group G.disjoint G.quotient

/-- The area-weighted radial derivative of the lifted function. -/
private def flux (z : ℍ) (f : ℍ → ℝ) (r : ℝ) : ℝ :=
  2 * π * sinh r * deriv (circleMean z f) r

/-- The localized weak equation after the radial energy pairing is
written in circle coordinates on an embedded unit disk. -/
def AnnularIdentity (f load : ℍ → ℝ) : Prop :=
  ∀ (z : ℍ) (r : ℝ), r ∈ Ioo 0 1 → ∀ ε ∈ Ioo 0 (1 - r),
    (∫ s in r..r + ε, flux z f s * deriv (WeakRadialCutoff.cutoff r ε) s) =
      ∫ w in ball z 1, load w * WeakRadialCutoff.cutoff r ε (dist w z)

theorem radial_green (G : Geometry) (hG : injRadiusAtLeastOne G)
    {v d : Space → ℝ}
    (hC1 : ContDiffOn ℝ 1 (upperCoordinates (fun w => (v (G.projection w) : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet)
    (hd : MemLp d 2 (nativeVolume G))
    (hweak : AnnularIdentity (v ∘ G.projection) (d ∘ G.projection))
    (z : ℍ) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    -(2 * π * sinh r) * deriv (circleMean z (v ∘ G.projection)) r =
      ∫ w in ball z r, d (G.projection w) := by
  let μ := (volume : Measure ℍ).restrict (ball z 1)
  have hfin : (volume : Measure ℍ) (ball z 1) ≠ ⊤ :=
    ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt
      (lt_top_iff_ne_top.mpr (isCompact_closedBall z 1).measure_ne_top))
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hfin
  have hdisk : MemLp (d ∘ G.projection) 2 μ := DiskEmbedding.disk_memLp G hG z le_rfl hd
  have hload : Integrable (d ∘ G.projection) μ := hdisk.integrable (by norm_num)
  have hsphere : {w : ℍ | dist w z = r} = sphere z r := by
    ext w
    simp only [mem_setOf_eq, mem_sphere]
  have hbase : ∀ᵐ w : ℍ ∂volume, dist w z ≠ r := ae_iff.mpr (by
    rw [show {w : ℍ | ¬ dist w z ≠ r} = {w : ℍ | dist w z = r} by
      ext w
      simp only [mem_setOf_eq, not_not], hsphere]
    exact HyperbolicSphereNull.sphere_volume_zero z r)
  have hboundary : ∀ᵐ w ∂μ, dist w z ≠ r :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).ae_le hbase
  have hflux : Continuous (flux z (v ∘ G.projection)) :=
    (continuous_const.mul Real.continuous_sinh).mul
      (HyperbolicRadialFlux.circleMean_deriv_continuous z
        (f := v ∘ G.projection) hC1)
  have h := WeakRadialCutoff.green_of_cutoff_tests μ (fun w => dist w z)
    (d ∘ G.projection) (continuous_id.dist continuous_const).measurable hload
    (flux z (v ∘ G.projection)) hflux r (1 - r) (sub_pos.mpr hr.2) hboundary
    (hweak z r hr)
  have hpre : (fun w : ℍ => dist w z) ⁻¹' Iio r = ball z r := rfl
  rw [hpre, show μ = (volume : Measure ℍ).restrict (ball z 1) from rfl,
    Measure.restrict_restrict measurableSet_ball,
    inter_eq_left.mpr (ball_subset_ball hr.2.le)] at h
  simpa only [flux, neg_mul, Function.comp_apply] using h

/-- The uniform disk estimate uses the actual native L² representatives
and the same weak equation for every annular test. -/
theorem disk_transfer_of_annular_tests (G : Geometry) (hG : injRadiusAtLeastOne G)
    {v d : Space → ℝ}
    (hC1 : ContDiffOn ℝ 1 (upperCoordinates (fun w => (v (G.projection w) : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet)
    (hv : MemLp v 2 (nativeVolume G)) (hd : MemLp d 2 (nativeVolume G))
    (hweak : AnnularIdentity (v ∘ G.projection) (d ∘ G.projection)) :
    sSup (range (fun p => |v p|)) ≤
      nativeL2 G v / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) ∧
    nativeL2 G v / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) ≤
      (6 / 10) * nativeL2 G v + (3 / 10) * nativeL2 G d := by
  have hc := hC1.continuousOn.comp_continuous UpperHalfPlane.continuous_coe
    (fun w => w.im_pos)
  have hF : Continuous (v ∘ G.projection) := by
    refine (Complex.continuous_re.comp hc).congr ?_
    intro w
    simp only [Function.comp_apply, upperCoordinates, UpperHalfPlane.ofComplex_apply,
      Complex.ofReal_re]
  have hdiff (z : ℍ) : DifferentiableOn ℝ (circleMean z (v ∘ G.projection)) (Ioo 0 1) :=
    ((HyperbolicRadialFlux.circleMean_contDiff z (f := v ∘ G.projection) hC1).differentiable
      one_ne_zero).differentiableOn
  exact NativeDiskTransfer.disk_transfer_of_radial_flux G hG hF hdiff
    (fun z _ hr => radial_green G hG hC1 hd hweak z hr) hv hd

end Bolza.KYBall.NativeAnnularTransfer

#print axioms Bolza.KYBall.NativeAnnularTransfer.radial_green
#print axioms Bolza.KYBall.NativeAnnularTransfer.disk_transfer_of_annular_tests
