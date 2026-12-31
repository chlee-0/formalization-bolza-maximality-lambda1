/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.DiskEmbedding
import Bolza.KYBall.EigenMaximumJensen
import Bolza.KYBall.EigenMaximumParity
import Bolza.KYBall.HyperbolicRadialFlux

noncomputable section

namespace Bolza.KYBall.NativeMaximumDisk

open GluedCurve MeasureTheory Metric Real Set
open scoped UpperHalfPlane
open WPNativeBolzaEvaluation (Geometry)
open RadialCoordinates
open HyperbolicRadialFlux (laplacian)

private abbrev vol (G : Geometry) : Measure Space :=
  LocalMaximalityCurveDensityTransport.sourceVolume
    G.metric G.group G.disjoint G.quotient

/-- A maximum bounds the disk integral of the eigenfunction's Laplacian. -/
theorem laplacian_disk_le {f : ℍ → ℝ} {z : ℍ} {m e r : ℝ}
    (hf : Continuous f) (hm : ∀ w, f w ≤ m) (he : 0 ≤ e)
    (hΔ : ∀ w, laplacian f w = e * f w) (hr : 0 ≤ r) :
    (∫ w in ball z r, laplacian f w) ≤ e * m * (2 * π * (Real.cosh r - 1)) := by
  have hc : Continuous (fun w => e * f w) := hf.const_mul e
  have hi := HyperbolicPolarIntegral.integrable_closedDisk hc z r
  have hk := HyperbolicPolarIntegral.integrable_closedDisk
    (f := fun _ => e * m) continuous_const z r
  calc
    _ = ∫ w in ball z r, e * f w := setIntegral_congr_fun measurableSet_ball fun w _ => hΔ w
    _ ≤ ∫ _ in ball z r, e * m :=
      integral_mono hi hk fun w => mul_le_mul_of_nonneg_left (hm w) he
    _ = _ := by
      simp only [integral_const, measureReal_restrict_apply_univ, smul_eq_mul,
        HyperbolicPolarIntegral.disk_area z hr]
      exact mul_comm _ _

private theorem weighted_jensen (z : ℍ) {f : ℍ → ℝ} (hf : Continuous f)
    {a r : ℝ} (hr : r ∈ Icc 0 a) :
    (max (circleMean z f r) 0)^2 ≤ circleMean z (fun w => (max (f w) 0)^2) r := by
  have ht : diskRadius r ∈ Icc 0 (diskRadius a) :=
    ⟨by simpa only [radius_zero] using radius_mono hr.1, radius_mono hr.2⟩
  have hF : ContinuousOn (f ∘ ThinPartCayleySchwarz.fromDisk z)
      (closedBall (0 : ℂ) (diskRadius a)) := by
    apply hf.comp_continuousOn
    intro u hu
    have hu' := (mem_closedBall_zero_iff.1 hu).trans_lt (Real.tanh_lt_one (a / 2))
    exact (WPDiskVolume.fromDisk_real_analyticAt z u hu').continuousAt.continuousWithinAt
  exact EigenMaximumJensen.circleAverage_positive_jensen ht hF

/-- Circle Jensen and disk embedding transfer radial positive mass to the native surface. -/
theorem radial_mass_le (G : Geometry) (hG : DiskEmbedding.injRadiusAtLeastOne G)
    (z : ℍ) {v : Space → ℝ} (hv : MemLp v 2 (vol G))
    (hf : Continuous (v ∘ G.projection)) {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    (∫ r in (0 : ℝ)..a, 2 * π * Real.sinh r * (max (circleMean z (v ∘ G.projection) r) 0)^2) ≤
      ∫ p, (max (v p) 0)^2 ∂(vol G) := by
  let f := v ∘ G.projection
  let q := fun w : ℍ => (max (f w) 0)^2
  have hq : Continuous q := (hf.max continuous_const).pow 2
  have hs : ContinuousOn (fun r => 2 * π * Real.sinh r) (Icc 0 a) :=
    (continuous_const.mul Real.continuous_sinh).continuousOn
  have hpos : ContinuousOn (fun r => max (circleMean z f r) 0) (Icc 0 a) :=
    continuous_max.comp_continuousOn
      ((circleMean_continuous (z := z) (R := a) hf).prodMk continuousOn_const)
  have hleft := (hs.mul (hpos.pow 2)).intervalIntegrable_of_Icc (μ := volume) ha
  have hright := (hs.mul (circleMean_continuous (z := z) (R := a) hq)).intervalIntegrable_of_Icc (μ := volume) ha
  have htwo : (0 : ℝ) ≤ 2 := by norm_num
  calc
    _ ≤ ∫ r in (0 : ℝ)..a, 2 * π * Real.sinh r * circleMean z q r :=
      intervalIntegral.integral_mono_on ha hleft hright fun r hr =>
        mul_le_mul_of_nonneg_left (weighted_jensen z hf hr)
          (mul_nonneg (mul_nonneg htwo Real.pi_pos.le)
            (Real.sinh_nonneg_iff.mpr hr.1))
    _ = ∫ w in ball z a, q w := (HyperbolicPolarIntegral.integral_eq_radial_mean z hq ha).symm
    _ ≤ _ := DiskEmbedding.disk_square_integral_le G hG z ha1
      (EigenMaximumParity.memLp_pos_part hv)

end Bolza.KYBall.NativeMaximumDisk
