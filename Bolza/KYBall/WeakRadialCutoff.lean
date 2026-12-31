/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Smooth annular tests for the radial weak Green identity. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.WeakRadialCutoff

open Filter Metric Set MeasureTheory
open scoped Topology ContDiff

def rise (r ε s : ℝ) : ℝ := Real.smoothTransition ((s - r) / ε)

/-- The cutoff equals one up to the radius and zero past the annulus. -/
def cutoff (r ε s : ℝ) : ℝ := 1 - rise r ε s

theorem cutoff_of_le {r ε s : ℝ} (hε : 0 < ε) (hs : s ≤ r) :
    cutoff r ε s = 1 := by
  have hz : (s - r) / ε ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hε.le
  simp only [cutoff, rise, Real.smoothTransition.zero_of_nonpos hz, sub_zero]

theorem cutoff_of_add_le {r ε s : ℝ} (hε : 0 < ε) (hs : r + ε ≤ s) :
    cutoff r ε s = 0 := by
  have ho : 1 ≤ (s - r) / ε := by
    apply (le_div_iff₀ hε).mpr
    linarith only [hs]
  simp only [cutoff, rise, Real.smoothTransition.one_of_one_le ho, sub_self]

private theorem rise_contDiff (r ε : ℝ) {n : ENat} :
    ContDiff ℝ (n : ℕ∞ω) (rise r ε) := by
  have h : ContDiff ℝ (n : ℕ∞ω) (fun s : ℝ => (s - r) / ε) := by
    simp only [div_eq_mul_inv]
    exact (contDiff_id.sub contDiff_const).mul contDiff_const
  exact (Real.smoothTransition.contDiff (n := n)).comp h

theorem cutoff_contDiff (r ε : ℝ) {n : ENat} :
    ContDiff ℝ (n : ℕ∞ω) (cutoff r ε) :=
  contDiff_const.sub (rise_contDiff r ε)

theorem cutoff_mem (r ε s : ℝ) : cutoff r ε s ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

private theorem cutoff_eventually_eq (r s : ℝ) (hne : s ≠ r) :
    (fun ε => cutoff r ε s) =ᶠ[𝓝[>] (0 : ℝ)]
      fun _ => (Iio r).indicator (fun _ => (1 : ℝ)) s := by
  rcases lt_or_gt_of_ne hne with hs | hs
  · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    rw [cutoff_of_le hε hs.le, indicator_of_mem hs]
  · have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < s - r :=
      nhdsWithin_le_nhds (eventually_lt_nhds (sub_pos.mpr hs))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall] with ε hε hh
    rw [cutoff_of_add_le hε (by linarith only [hh]), indicator_of_notMem (not_lt.mpr hs.le)]

/-- The weak Laplacian load against the cutoff tends to the disk load.
The measure can be restricted to a fixed larger disk before applying
this theorem. The radius level has measure zero in that measure. -/
theorem tendsto_load {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (distance load : X → ℝ) (hdistance : Measurable distance) (hload : Integrable load μ)
    (r : ℝ) (hboundary : ∀ᵐ x ∂μ, distance x ≠ r) :
    Tendsto (fun ε : ℝ => ∫ x, load x * cutoff r ε (distance x) ∂μ)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ x in distance ⁻¹' Iio r, load x ∂μ)) := by
  have hD : MeasurableSet (distance ⁻¹' Iio r) := hdistance measurableSet_Iio
  rw [← integral_indicator hD]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖load x‖)
  · exact Eventually.of_forall fun ε => hload.aestronglyMeasurable.mul
      (((cutoff_contDiff r ε (n := 0)).continuous.measurable.comp hdistance).aestronglyMeasurable)
  · exact Eventually.of_forall fun ε => ae_of_all μ fun x => by
      obtain ⟨h0, h1⟩ := cutoff_mem r ε (distance x)
      rw [norm_mul, Real.norm_eq_abs (cutoff r ε (distance x)), abs_of_nonneg h0]
      exact mul_le_of_le_one_right (norm_nonneg _) h1
  · exact hload.norm
  · filter_upwards [hboundary] with x hx
    have he := cutoff_eventually_eq r (distance x) hx
    apply tendsto_const_nhds.congr'
    filter_upwards [he] with ε hε
    rw [hε]
    by_cases hm : distance x < r
    · rw [indicator_of_mem hm, indicator_of_mem hm, mul_one]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, mul_zero]

def weight (r ε : ℝ) : ℝ → ℝ := deriv (rise r ε)

theorem cutoff_deriv (r ε s : ℝ) : deriv (cutoff r ε) s = -weight r ε s := by
  have h := ((rise_contDiff r ε (n := 1)).differentiable one_ne_zero s).hasDerivAt
  change deriv ((fun _ : ℝ => 1) - rise r ε) s = -deriv (rise r ε) s
  simpa only [zero_sub] using ((hasDerivAt_const s (1 : ℝ)).sub h).deriv

theorem weight_nonneg {r ε : ℝ} (hε : 0 < ε) (s : ℝ) : 0 ≤ weight r ε s := by
  have hmono : Monotone (rise r ε) :=
    Real.smoothTransition.monotone.comp
      (fun _ _ h => div_le_div_of_nonneg_right (sub_le_sub_right h r) hε.le)
  exact hmono.deriv_nonneg

private theorem weight_continuous (r ε : ℝ) : Continuous (weight r ε) :=
  (rise_contDiff r ε (n := 1)).continuous_deriv_one

theorem integral_weight (r : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ s in r..r + ε, weight r ε s) = 1 := by
  have hi := (weight_continuous r ε).intervalIntegrable (μ := volume) r (r + ε)
  have h := intervalIntegral.integral_deriv_eq_sub
    (fun s _ => (rise_contDiff r ε (n := 1)).differentiable one_ne_zero s) hi
  have he : (r + ε - r) / ε = 1 := by rw [add_sub_cancel_left, div_self hε.ne']
  simpa only [weight, rise, he, sub_self, zero_div, Real.smoothTransition.zero_of_nonpos le_rfl,
    Real.smoothTransition.one_of_one_le le_rfl, sub_zero] using h

/-- The radial flux limit allows the inner radius to vary with the cutoff width. -/
theorem tendsto_moving_annulus (F : ℝ → ℝ) (hF : Continuous F) (radius : ℝ → ℝ) (r : ℝ)
    (hr : Tendsto radius (𝓝[>] (0 : ℝ)) (𝓝 r)) :
    Tendsto (fun ε : ℝ => ∫ s in radius ε..radius ε + ε, F s * weight (radius ε) ε s)
      (𝓝[>] (0 : ℝ)) (𝓝 (F r)) := by
  apply Metric.tendsto_nhds.mpr
  intro η hη
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousAt_iff.mp hF.continuousAt (η / 2) (half_pos hη)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ ball 0 (δ / 2) :=
    nhdsWithin_le_nhds (ball_mem_nhds _ (half_pos hδ))
  have hrad : ∀ᶠ ε in 𝓝[>] (0 : ℝ), radius ε ∈ ball r (δ / 2) :=
    hr (ball_mem_nhds _ (half_pos hδ))
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  filter_upwards [hsmall, hpos, hrad] with ε hsm hε hR
  have hεpos : 0 < ε := hε
  have hεδ : ε < δ / 2 := by simpa [Real.dist_eq, abs_of_pos hεpos] using mem_ball.mp hsm
  have hclose (s : ℝ) (hs : s ∈ Icc (radius ε) (radius ε + ε)) :
      |F s - F r| < η / 2 := by
    have hsε : dist s (radius ε) ≤ ε := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
      linarith only [hs.2]
    have hsr : dist s r < δ := by
      have htri := dist_triangle s (radius ε) r
      linarith only [hsε, hεδ, mem_ball.mp hR, htri]
    simpa only [Real.dist_eq] using hnear hsr
  have hw := weight_continuous (radius ε) ε
  have hInt := (hF.mul hw).intervalIntegrable (μ := volume) (radius ε) (radius ε + ε)
  have hlo := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hεpos.le)
    ((continuous_const.mul hw).intervalIntegrable (μ := volume) _ _) hInt
    (fun s hs => mul_le_mul_of_nonneg_right
      (show F r - η / 2 ≤ F s by linarith only [(abs_lt.mp (hclose s hs)).1])
      (weight_nonneg hεpos s))
  have hhi := intervalIntegral.integral_mono_on (le_add_of_nonneg_right hεpos.le)
    hInt ((continuous_const.mul hw).intervalIntegrable (μ := volume) _ _)
    (fun s hs => mul_le_mul_of_nonneg_right
      (show F s ≤ F r + η / 2 by linarith only [(abs_lt.mp (hclose s hs)).2])
      (weight_nonneg hεpos s))
  simp only [Pi.mul_apply, intervalIntegral.integral_const_mul, integral_weight (radius ε) hεpos,
    mul_one] at hlo hhi
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith only [hlo, hhi, hη]

/-- Pairing a continuous radial flux with the negative derivative of the
cutoff converges to its value at the prescribed radius. -/
theorem tendsto_annulus (F : ℝ → ℝ) (hF : Continuous F) (r : ℝ) :
    Tendsto (fun ε : ℝ => ∫ s in r..r + ε, F s * weight r ε s)
      (𝓝[>] (0 : ℝ)) (𝓝 (F r)) :=
  tendsto_moving_annulus F hF (fun _ => r) r tendsto_const_nhds

/-- An annular cutoff equal to one near a vertex gives no limiting flux
if the circumference-weighted radial flux vanishes at zero. -/
theorem tendsto_vertex_flux (F : ℝ → ℝ) (hF : Continuous F) (h0 : F 0 = 0) :
    Tendsto (fun ε : ℝ => ∫ s in ε..ε + ε, F s * deriv (cutoff ε ε) s)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hr : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuous_id.continuousAt.mono_left nhdsWithin_le_nhds
  simpa only [cutoff_deriv, mul_neg, intervalIntegral.integral_neg, h0, neg_zero]
    using (tendsto_moving_annulus F hF (fun ε => ε) 0 hr).neg

/-- A localized weak equation for the smooth annular tests gives the
radial Green identity by taking the limits of the two pairings. -/
theorem green_of_cutoff_tests {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (distance load : X → ℝ) (hdistance : Measurable distance) (hload : Integrable load μ)
    (F : ℝ → ℝ) (hF : Continuous F) (r δ : ℝ) (hδ : 0 < δ)
    (hboundary : ∀ᵐ x ∂μ, distance x ≠ r)
    (hweak : ∀ ε ∈ Ioo 0 δ,
      (∫ s in r..r + ε, F s * deriv (cutoff r ε) s) =
        ∫ x, load x * cutoff r ε (distance x) ∂μ) :
    -F r = ∫ x in distance ⁻¹' Iio r, load x ∂μ := by
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ :=
    nhdsWithin_le_nhds (eventually_lt_nhds hδ)
  refine tendsto_nhds_unique_of_eventuallyEq (tendsto_annulus F hF r).neg
    (tendsto_load μ distance load hdistance hload r hboundary) ?_
  filter_upwards [hpos, hsmall] with ε hεpos hεδ
  rw [← hweak ε ⟨hεpos, hεδ⟩]
  simp only [cutoff_deriv, mul_neg, intervalIntegral.integral_neg]

end Bolza.KYBall.WeakRadialCutoff

#print axioms Bolza.KYBall.WeakRadialCutoff.cutoff_deriv
#print axioms Bolza.KYBall.WeakRadialCutoff.tendsto_load
#print axioms Bolza.KYBall.WeakRadialCutoff.integral_weight
#print axioms Bolza.KYBall.WeakRadialCutoff.tendsto_moving_annulus
#print axioms Bolza.KYBall.WeakRadialCutoff.tendsto_annulus
#print axioms Bolza.KYBall.WeakRadialCutoff.tendsto_vertex_flux
#print axioms Bolza.KYBall.WeakRadialCutoff.green_of_cutoff_tests
