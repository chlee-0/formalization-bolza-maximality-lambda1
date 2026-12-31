/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartVertexJoukowski
public import Bolza.ThinPartVertexGaussTensor
public import Mathlib.Analysis.Complex.CauchyIntegral

/-! Genuine annular contour candidates and their geometric norm bounds.
Laurent expansion and identification with Chebyshev coefficients remain separate. -/
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartVertexContourCoefficients
open Set Complex MeasureTheory
open ThinPartVertexJoukowski (annulus)

def coefficient (H : ℂ → ℂ) (rho : ℝ) (n : ℕ) : ℂ :=
  (2*Real.pi*I : ℂ)⁻¹ • ∮ z in C(0,rho),(z^(n+1))⁻¹*H z

/-- The constant mode is not doubled. These are candidates until expansion is proved. -/
def realCoefficient (H : ℂ → ℂ) (rho : ℝ) (n : ℕ) : ℝ :=
  if n=0 then (coefficient H rho n).re else 2*(coefficient H rho n).re

theorem sphere_mem (rho : ℝ) (hr : 1<rho) (z : ℂ) (hz : z∈Metric.sphere 0 rho) :
    z∈annulus rho := by
  have he : ‖z‖=rho := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
  refine ⟨?_,he.le⟩
  rw [he]
  exact ((inv_le_one₀ (by linarith : 0<rho)).mpr hr.le).trans hr.le

theorem integrand_analytic (H : ℂ → ℂ) (rho : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (n : ℕ) :
    AnalyticOnNhd ℂ (fun z : ℂ => (z^(n+1))⁻¹*H z) (annulus rho) := by
  intro z hz
  exact ((analyticAt_id.pow (n+1)).inv (pow_ne_zero _
    (ThinPartVertexJoukowski.annulus_nonzero rho hr z hz))).mul (hH z hz)

/-- Analyticity on the closed annulus derives genuine contour integrability. -/
theorem integrable (H : ℂ → ℂ) (rho : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (n : ℕ) :
    CircleIntegrable (fun z : ℂ => (z^(n+1))⁻¹*H z) 0 rho := by
  apply ContinuousOn.circleIntegrable (by linarith : 0≤rho)
  intro z hz
  apply ContinuousAt.continuousWithinAt
  have ha : AnalyticAt ℂ (fun z : ℂ => (z^(n+1))⁻¹*H z) z := by
    apply AnalyticAt.mul
    · exact (analyticAt_id.pow (n+1)).inv (pow_ne_zero _ (ThinPartVertexJoukowski.annulus_nonzero rho hr z (sphere_mem rho hr z hz)))
    · exact hH z (sphere_mem rho hr z hz)
  exact ha.continuousAt

/-- Cauchy-Goursat moves the genuine contour to radius1 through the admitted
annulus. No disk containing zero or supplied coefficient identity is used. -/
theorem unit_radius (H : ℂ → ℂ) (rho : ℝ) (hr : 1<rho)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (n : ℕ) :
    CircleIntegrable (fun z : ℂ => (z^(n+1))⁻¹*H z) 0 1 ∧
      coefficient H rho n=coefficient H 1 n := by
  have ha : AnalyticOnNhd ℂ (fun z : ℂ => (z^(n+1))⁻¹*H z)
      (Metric.closedBall 0 rho \ Metric.ball 0 1) := by
    apply (integrand_analytic H rho hr hH n).mono
    intro z hz
    have hu : ‖z‖≤rho := by simpa only [Metric.mem_closedBall,dist_zero_right] using hz.1
    have hl : 1≤‖z‖ := by simpa only [Metric.mem_ball,dist_zero_right,not_lt] using hz.2
    exact ⟨((inv_le_one₀ (by linarith : 0<rho)).mpr hr.le).trans hl,hu⟩
  constructor
  · apply ContinuousOn.circleIntegrable (by norm_num : (0:ℝ)≤1)
    apply ha.continuousOn.mono
    intro z hz
    have he : ‖z‖=1 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    constructor <;> simp only [Metric.mem_closedBall,Metric.mem_ball,dist_zero_right,he]
    · exact hr.le
    · norm_num
  · have he := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (c:=(0:ℂ)) (r:=1) (R:=rho) (by norm_num) hr.le (s:=(∅:Set ℂ)) Set.countable_empty
      ha.continuousOn (by
        intro z hz
        apply (ha z ?_).differentiableAt
        exact ⟨Metric.ball_subset_closedBall hz.1.1,
          fun hh => hz.1.2 (Metric.ball_subset_closedBall hh)⟩)
    unfold coefficient
    rw [he]

/-- The normalized contour estimate retains the exact rho^(-n), not an error law. -/
theorem coefficient_bound (H : ℂ → ℂ) (rho M : ℝ) (hr : 1<rho)
    (hM : ∀ z∈Metric.sphere 0 rho,‖H z‖≤M) (n : ℕ) :
    ‖coefficient H rho n‖≤M*(rho⁻¹)^n := by
  have hp : 0<rho := by linarith
  have hb := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
    (c:=(0:ℂ)) (f:=fun z : ℂ => (z^(n+1))⁻¹*H z) hp.le (C:=(rho^(n+1))⁻¹*M) (by
      intro z hz
      have he : ‖z‖=rho := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
      rw [norm_mul,norm_inv,norm_pow,he]
      exact mul_le_mul_of_nonneg_left (hM z hz) (inv_nonneg.mpr (pow_nonneg hp.le _)))
  change ‖coefficient H rho n‖≤rho*((rho^(n+1))⁻¹*M) at hb
  have he : rho*((rho^(n+1))⁻¹*M)=M*(rho⁻¹)^n := by
    calc
      _=(rho*rho⁻¹)*M*(rho^n)⁻¹ := by rw [pow_succ,mul_inv_rev];ring
      _=_ := by rw [mul_inv_cancel₀ hp.ne',one_mul,inv_pow]
  exact hb.trans_eq he

theorem realCoefficient_bound (H : ℂ → ℂ) (rho M : ℝ) (hr : 1<rho) (hM0 : 0≤M)
    (hM : ∀ z∈Metric.sphere 0 rho,‖H z‖≤M) (n : ℕ) :
    |realCoefficient H rho n|≤2*M*(rho⁻¹)^n := by
  have hb := (Complex.abs_re_le_norm (coefficient H rho n)).trans (coefficient_bound H rho M hr hM n)
  by_cases hn : n=0
  · subst n
    change |(coefficient H rho 0).re|≤2*M*(rho⁻¹)^0
    simpa only [pow_zero,mul_one] using hb.trans (by simpa only [pow_zero,mul_one] using (show M≤2*M by linarith))
  · rw [realCoefficient,ite_eq_right hn,abs_mul,show |(2:ℝ)|=2 by norm_num]
    nlinarith

/-- Both integrability and coefficient bounds follow from actual analytic/norm data. -/
theorem annular_candidates (H : ℂ → ℂ) (rho M : ℝ) (hr : 1<rho) (hM0 : 0≤M)
    (hH : AnalyticOnNhd ℂ H (annulus rho)) (hM : ∀ z∈annulus rho,‖H z‖≤M) :
    ∀ n : ℕ,CircleIntegrable (fun z : ℂ => (z^(n+1))⁻¹*H z) 0 rho ∧
      ‖coefficient H rho n‖≤M*(rho⁻¹)^n ∧ |realCoefficient H rho n|≤2*M*(rho⁻¹)^n := by
  intro n
  have hb : ∀ z∈Metric.sphere 0 rho,‖H z‖≤M := fun z hz => hM z (sphere_mem rho hr z hz)
  exact ⟨integrable H rho hr hH n,coefficient_bound H rho M hr hb n,
    realCoefficient_bound H rho M hr hM0 hb n⟩

/-- The candidate real Chebyshev series genuinely converges and is integrable;
this is not yet its identification with the supplied function. -/
theorem candidate_series_regular (H : ℂ → ℂ) (rho M : ℝ) (hr : 1<rho) (hM0 : 0≤M)
    (hM : ∀ z∈Metric.sphere 0 rho,‖H z‖≤M) :
    Summable (ThinPartVertexGaussSeries.pairBound (realCoefficient H rho)) ∧
    Continuous (ThinPartVertexGaussSeries.series (realCoefficient H rho)) ∧
    IntervalIntegrable (ThinPartVertexGaussSeries.series (realCoefficient H rho)) volume (-1) 1 := by
  have hs := ThinPartVertexGaussSeries.coefficient_pairs_summable rho M hr hM0
    (realCoefficient H rho) (realCoefficient_bound H rho M hr hM0 hM)
  exact ⟨hs,ThinPartVertexGaussSeries.series_continuous _ hs,
    ThinPartVertexGaussSeries.series_integrable _ hs⟩

/-- An actual nonzero contour candidate checks the normalization and constant-mode convention. -/
theorem constant_model (rho : ℝ) (hr : 1<rho) :
    coefficient (fun _ => (1:ℂ)) rho 0=1 ∧ realCoefficient (fun _ => (1:ℂ)) rho 0=1 := by
  have hi : (∮ z in C(0,rho),(z : ℂ)⁻¹)=2*Real.pi*I := by
    simpa only [sub_zero] using circleIntegral.integral_sub_inv_of_mem_ball
      (c:=(0:ℂ)) (w:=0) (R:=rho) (by simpa only [Metric.mem_ball,dist_self] using (by linarith : 0<rho))
  have he : coefficient (fun _ => (1:ℂ)) rho 0=1 := by
    simp only [coefficient,zero_add,pow_one,mul_one,hi,smul_eq_mul]
    exact inv_mul_cancel₀ (by simpa using (ne_of_gt Real.two_pi_pos) : (2*Real.pi*I : ℂ)≠0)
  exact ⟨he,by simp [realCoefficient,he]⟩

end Bolza.ThinPartVertexContourCoefficients
