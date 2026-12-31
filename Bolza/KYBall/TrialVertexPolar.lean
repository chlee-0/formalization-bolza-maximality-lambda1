/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.BranchTrial
import Bolza.KYBall.EuclideanPolarIntegral
import Bolza.KYBall.EuclideanRadialPair
import Bolza.KYBall.RadialCutoffSupport

/-! A scalar test times the trial gradient has vanishing flux through
the annulus of a shrinking cutoff around a vertex. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.TrialVertexPolar

open Complex Filter MeasureTheory Metric Real Set
open scoped ContDiff Topology
open WeakRadialCutoff (cutoff)
open EuclideanRadialPair (pairing)

private def profile (ε x : ℝ) : ℝ := cutoff ε ε (Real.sqrt x)

/-- The test cuts out a neighborhood of zero and is smooth there. -/
def vertexCutoff (ε : ℝ) : ℂ → ℝ := profile ε ∘ Complex.normSq

private theorem profile_smooth {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (profile ε) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x
  · exact (WeakRadialCutoff.cutoff_contDiff ε ε).contDiffAt.comp x
      (contDiffAt_id.sqrt hx.ne')
  · have hnear : x < ε ^ 2 := (le_of_not_gt hx).trans_lt (pow_pos hε 2)
    apply (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds hnear] with y hy
    have hroot := Real.sqrt_le_sqrt hy.le
    rw [Real.sqrt_sq hε.le] at hroot
    exact WeakRadialCutoff.cutoff_of_le hε hroot

theorem vertexCutoff_smooth {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (vertexCutoff ε) :=
  (profile_smooth hε).comp (BranchTrial.smooth_normSq.of_le (by simp))

private theorem radius_deriv {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    deriv (cutoff ε ε) s = deriv (profile ε) (s ^ 2) * (2 * s) := by
  have he : (fun t : ℝ => profile ε (t ^ 2)) =ᶠ[𝓝 s] cutoff ε ε := by
    filter_upwards [eventually_gt_nhds hs] with t ht
    simp only [profile, Real.sqrt_sq ht.le]
  rw [← he.deriv_eq]
  have hd := (profile_smooth hε).differentiable (by simp) (s ^ 2)
  simpa [Function.comp_def] using
    (hd.hasDerivAt.comp s (hasDerivAt_pow 2 s)).deriv

private def radialMoment (f η : ℂ → ℝ) (z : ℂ) : ℝ := η z * fderiv ℝ f z z

private def flux (f η : ℂ → ℝ) (s : ℝ) : ℝ :=
  2 * π * circleAverage (radialMoment f η) 0 |s|

private theorem flux_continuous {f η : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hη : Continuous η) :
    Continuous (flux f η) := by
  have hA : Continuous (radialMoment f η) :=
    hη.mul ((hf.continuous_fderiv one_ne_zero).clm_apply continuous_id)
  have hm : ContinuousOn (circleAverage (radialMoment f η) 0) (Ici (0 : ℝ)) :=
    hA.continuousOn.circleAverage (fun _ hs => hs)
  exact continuous_const.mul (hm.comp_continuous continuous_abs
    (fun x => mem_Ici.mpr (abs_nonneg x)))

/-- In the Euclidean conformal coordinates at a vertex, the flux term from
the derivative of the puncture cutoff tends to zero for a C¹ trial and a
continuous multiplier. -/
theorem tendsto_vertex_pairing_on_ball {r : ℝ} (hr : 0 < r)
    {f η : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hη : Continuous η) :
    Tendsto (fun ε : ℝ => ∫ z in ball (0 : ℂ) r, η z * pairing f (vertexCutoff ε) z)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hFlux := flux_continuous hf hη
  have h0 : flux f η 0 = 0 := by
    simp [flux, radialMoment, circleAverage_zero]
  apply (WeakRadialCutoff.tendsto_vertex_flux _ hFlux h0).congr'
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < r / 2 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (half_pos hr))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hsmall] with ε hε hsmall
  have hεpos : 0 < ε := hε
  have hcut := (vertexCutoff_smooth hεpos).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  have hF := hf.continuous_fderiv one_ne_zero
  have hT := hcut.continuous_fderiv one_ne_zero
  let E : ℂ → ℝ := fun z => η z * pairing f (vertexCutoff ε) z
  have hE : Continuous E := hη.mul
    (((hF.clm_apply continuous_const).mul (hT.clm_apply continuous_const)).add
      ((hF.clm_apply continuous_const).mul (hT.clm_apply continuous_const)))
  have hEint : IntegrableOn E (ball (0 : ℂ) r) :=
    (hE.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℂ) r)).mono_set
      ball_subset_closedBall
  change (∫ s in ε..ε + ε, flux f η s * deriv (cutoff ε ε) s) =
    ∫ z in ball (0 : ℂ) r, E z
  rw [EuclideanPolarIntegral.integral_eq_circleAverage hr.le hEint,
    ← RadialCutoffSupport.integral_to_radius_eq_annulus (R := r) _ hFlux hεpos.le hεpos (by linarith),
    intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  have hmean : circleAverage E 0 s =
      (2 * deriv (profile ε) (s ^ 2)) * circleAverage (radialMoment f η) 0 s := by
    have he : circleAverage E 0 s =
        circleAverage ((2 * deriv (profile ε) (s ^ 2)) • radialMoment f η) 0 s := by
      apply circleAverage_congr_sphere
      intro z hz
      have hn : ‖z‖ = s := mem_sphere_zero_iff_norm.mp
        (by simpa only [abs_of_nonneg hs.1.le] using hz)
      have hsq : normSq z = s ^ 2 := by rw [normSq_eq_norm_sq, hn]
      have hder := ((profile_smooth hεpos).differentiable (by simp) (normSq z)).hasDerivAt
      change η z * pairing f (profile ε ∘ normSq) z =
        (2 * deriv (profile ε) (s ^ 2)) * (η z * fderiv ℝ f z z)
      rw [EuclideanRadialPair.pairing_normSq f hder, hsq]
      ring
    rw [he, circleAverage_smul, smul_eq_mul]
  change (2 * π * circleAverage (radialMoment f η) 0 |s|) * deriv (cutoff ε ε) s =
    (2 * π * s) • circleAverage E 0 s
  rw [abs_of_nonneg hs.1.le, radius_deriv hεpos hs.1, smul_eq_mul, hmean]
  ring

/-- The unit-ball specialization of the vanishing flux. -/
theorem tendsto_vertex_pairing {f η : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hη : Continuous η) :
    Tendsto (fun ε : ℝ => ∫ z in ball (0 : ℂ) 1, η z * pairing f (vertexCutoff ε) z)
      (𝓝[>] (0 : ℝ)) (𝓝 0) :=
  tendsto_vertex_pairing_on_ball zero_lt_one hf hη

end Bolza.KYBall.TrialVertexPolar

#print axioms Bolza.KYBall.TrialVertexPolar.vertexCutoff_smooth
#print axioms Bolza.KYBall.TrialVertexPolar.tendsto_vertex_pairing
#print axioms Bolza.KYBall.TrialVertexPolar.tendsto_vertex_pairing_on_ball
