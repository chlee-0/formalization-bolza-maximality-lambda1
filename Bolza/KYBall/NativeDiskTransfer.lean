/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.DiskCauchySchwarz
import Bolza.KYBall.DiskEmbedding
import Bolza.KYBall.DiskTransferEstimate
import Bolza.KYBall.HyperbolicRadialFlux
import Bolza.KYBall.HyperbolicPolarIntegral

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.NativeDiskTransfer

open GluedCurve MeasureTheory Metric Real Set
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open SpectralTrace.EigenfunctionMultiplierDisk (upperCoordinates)
open DiskEmbedding (injRadiusAtLeastOne bolza_injRadiusAtLeastOne)
open RadialCoordinates (circleMean)

private abbrev vol (G : Geometry) : Measure Space :=
  LocalMaximalityCurveDensityTransport.sourceVolume
    G.metric G.group G.disjoint G.quotient

/-- The native (L^2)-norm, expressed through the square integral. -/
def nativeL2 (G : Geometry) (v : Space → ℝ) : ℝ :=
  √(∫ x, v x ^ 2 ∂(vol G))

private theorem disk_integral_bound (G : Geometry) (hG : injRadiusAtLeastOne G)
    (z : ℍ) {r : ℝ} (hr : 0 ≤ r) (hr₁ : r ≤ 1)
    {v : Space → ℝ} (hv : MemLp v 2 (vol G)) :
    |∫ w in ball z r, v (G.projection w)| ≤ nativeL2 G v * √(2 * π * (cosh r - 1)) := by
  have hfin : (volume : Measure ℍ) (ball z r) ≠ ⊤ :=
    ne_of_lt ((measure_mono ball_subset_closedBall).trans_lt
      (lt_top_iff_ne_top.mpr (isCompact_closedBall z r).measure_ne_top))
  letI finiteDisk : IsFiniteMeasure ((volume : Measure ℍ).restrict (ball z r)) :=
    isFiniteMeasure_restrict.mpr hfin
  have h := DiskCauchySchwarz.abs_integral_le (DiskEmbedding.disk_memLp G hG z hr₁ hv)
  rw [measureReal_restrict_apply_univ, HyperbolicPolarIntegral.disk_area z hr] at h
  unfold nativeL2
  exact h.trans (mul_le_mul_of_nonneg_right
    (sqrt_le_sqrt (DiskEmbedding.disk_square_integral_le G hG z hr₁ hv)) (sqrt_nonneg _))

/-- The signed radial flux is the Laplacian integral on the embedded native disk. -/
theorem radial_mean_identity (G : Geometry) (hG : injRadiusAtLeastOne G)
    (z : ℍ) {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) {v d : Space → ℝ}
    (hC2 : ContDiffOn ℝ 2 (upperCoordinates (fun w => (v (G.projection w) : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet)
    (hΔ : ∀ w : ℍ, d (G.projection w) = HyperbolicRadialFlux.laplacian (v ∘ G.projection) w)
    (hd : AEStronglyMeasurable d (vol G)) :
    -(2 * π * sinh r) * deriv (circleMean z (v ∘ G.projection)) r =
      ∫ p in G.projection '' ball z r, d p ∂(vol G) := by
  rw [← DiskEmbedding.disk_integral_eq G hG z hr₁ hd]
  calc
    _ = ∫ w in ball z r, HyperbolicRadialFlux.laplacian (v ∘ G.projection) w :=
      HyperbolicRadialFlux.radial_mean_identity z (f := v ∘ G.projection) hC2 hr
    _ = _ := setIntegral_congr_fun measurableSet_ball fun w _ => (hΔ w).symm

private theorem pointwise_transfer (G : Geometry) (hG : injRadiusAtLeastOne G)
    {v d : Space → ℝ} (hc : Continuous (v ∘ G.projection))
    (hderiv : ∀ z : ℍ, DifferentiableOn ℝ (circleMean z (v ∘ G.projection)) (Ioo 0 1))
    (hΔ : ∀ (z : ℍ) (r : ℝ), r ∈ Ioo 0 1 →
      -(2 * π * sinh r) * deriv (circleMean z (v ∘ G.projection)) r =
        ∫ w in ball z r, d (G.projection w))
    (hv : MemLp v 2 (vol G)) (hd : MemLp d 2 (vol G)) (z : ℍ) :
    |v (G.projection z)| ≤
      nativeL2 G v / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) := by
  let F : ℍ → ℝ := v ∘ G.projection
  have hflux (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      |2 * π * sinh r * deriv (circleMean z F) r| ≤
        nativeL2 G d * √(2 * π * (cosh r - 1)) := by
    have h := disk_integral_bound G hG z hr.1.le hr.2.le hd
    rw [← hΔ z r hr, neg_mul, abs_neg] at h
    exact h
  have hmean : (∫ w in ball z (1 : ℝ), F w) =
      2 * π * ∫ r in (0 : ℝ)..1, sinh r * circleMean z F r := by
    rw [HyperbolicPolarIntegral.integral_eq_radial_mean z (f := F) hc zero_le_one,
      ← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro r _
    ring
  have hb : ContinuousOn (circleMean z F) (Icc (0 : ℝ) 1) :=
    RadialCoordinates.circleMean_continuous hc
  have h := (DiskTransferEstimate.disk_transfer hb (hderiv z) hflux hmean
    (disk_integral_bound G hG z zero_le_one le_rfl hv) (sqrt_nonneg _) (sqrt_nonneg _)).1
  simpa only [RadialCoordinates.circleMean_zero, F, Function.comp_apply] using h

private theorem projection_surjective (G : Geometry) : Function.Surjective G.projection := by
  intro x
  obtain ⟨q, rfl⟩ := G.quotient.surjective x
  obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
  exact ⟨z, (G.projection_eq z).symm⟩

/-- Disk transfer from the radial Green identity. The Laplacian
representative is used through its disk integrals. -/
theorem disk_transfer_of_radial_flux (G : Geometry) (hG : injRadiusAtLeastOne G)
    {v d : Space → ℝ} (hc : Continuous (v ∘ G.projection))
    (hderiv : ∀ z : ℍ, DifferentiableOn ℝ (circleMean z (v ∘ G.projection)) (Ioo 0 1))
    (hΔ : ∀ (z : ℍ) (r : ℝ), r ∈ Ioo 0 1 →
      -(2 * π * sinh r) * deriv (circleMean z (v ∘ G.projection)) r =
        ∫ w in ball z r, d (G.projection w))
    (hv : MemLp v 2 (vol G)) (hd : MemLp d 2 (vol G)) :
    sSup (range (fun p => |v p|)) ≤
      nativeL2 G v / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) ∧
    nativeL2 G v / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) ≤
      (6 / 10) * nativeL2 G v + (3 / 10) * nativeL2 G d := by
  refine ⟨?_, DiskTransferConstants.disk_transfer_rounding (sqrt_nonneg _) (sqrt_nonneg _)⟩
  apply csSup_le ⟨_, mem_range_self (G.projection UpperHalfPlane.I)⟩
  rintro _ ⟨p, rfl⟩
  obtain ⟨z, rfl⟩ := projection_surjective G p
  exact pointwise_transfer G hG hc hderiv hΔ hv hd z

/-- The disk transfer estimate of KY on the native Bolza metric, with the unit injectivity
radius explicit. -/
theorem disk_transfer_of_injRadiusAtLeastOne (G : Geometry) (hG : injRadiusAtLeastOne G)
    {v d : Space → ℝ}
    (hC2 : ContDiffOn ℝ 2 (upperCoordinates (fun w => (v (G.projection w) : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet)
    (hΔ : ∀ w : ℍ, d (G.projection w) = HyperbolicRadialFlux.laplacian (v ∘ G.projection) w)
    (hv : MemLp v 2 (vol G)) (hd : MemLp d 2 (vol G)) :
    sSup (range (fun p => |v p|)) ≤
      nativeL2 G v / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) ∧
    nativeL2 G v / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) ≤
      (6 / 10) * nativeL2 G v + (3 / 10) * nativeL2 G d := by
  refine disk_transfer_of_radial_flux G hG (HyperbolicRadialFlux.function_continuous hC2)
    (fun z r _ => (HyperbolicRadialFlux.circleMean_differentiableAt z hC2 r).differentiableWithinAt)
    ?_ hv hd
  intro z r hr
  rw [HyperbolicRadialFlux.radial_mean_identity z (f := v ∘ G.projection) hC2 hr.1]
  exact setIntegral_congr_fun measurableSet_ball (fun w _ => (hΔ w).symm)

/-- KY disk transfer on Bolza, with embedded disks supplied by the native systole theorem. -/
theorem disk_transfer (G : Geometry) {v d : Space → ℝ}
    (hC2 : ContDiffOn ℝ 2 (upperCoordinates (fun w => (v (G.projection w) : ℂ)))
      UpperHalfPlane.upperHalfPlaneSet)
    (hΔ : ∀ w : ℍ, d (G.projection w) = HyperbolicRadialFlux.laplacian (v ∘ G.projection) w)
    (hv : MemLp v 2 (vol G)) (hd : MemLp d 2 (vol G)) :
    sSup (range (fun p => |v p|)) ≤
      nativeL2 G v / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) ∧
    nativeL2 G v / √(2 * π * (cosh 1 - 1)) + nativeL2 G d / (2 * √π) ≤
      (6 / 10) * nativeL2 G v + (3 / 10) * nativeL2 G d :=
  disk_transfer_of_injRadiusAtLeastOne G (bolza_injRadiusAtLeastOne G) hC2 hΔ hv hd

end Bolza.KYBall.NativeDiskTransfer


#print axioms Bolza.KYBall.NativeDiskTransfer.disk_transfer_of_radial_flux
#print axioms Bolza.KYBall.NativeDiskTransfer.disk_transfer_of_injRadiusAtLeastOne
#print axioms Bolza.KYBall.NativeDiskTransfer.disk_transfer
