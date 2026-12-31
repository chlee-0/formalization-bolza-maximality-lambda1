/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue

/-! The inverse of the holomorphic transition in the native member chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeMemberHolomorphicInverse

open Complex Filter Metric Set
open scoped Topology

private theorem eventually_deriv_ne_zero (e : OpenPartialHomeomorph ℂ ℂ)
    (he : AnalyticOnNhd ℂ e e.source) {z : ℂ} (hz : z ∈ e.source) :
    ∀ᶠ v in 𝓝[≠] z, deriv e v ≠ 0 := by
  rcases (he z hz).deriv.eventually_eq_zero_or_eventually_ne_zero with hzero | hne
  · obtain ⟨r, hr, hBall⟩ := Metric.eventually_nhds_iff_ball.mp
      (hzero.and (e.open_source.mem_nhds hz))
    let t : ℂ := (r / 2 : ℝ)
    have ht : z + t ∈ ball z r := by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
      change ‖((r / 2 : ℝ) : ℂ)‖ < r
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    have hConst : e (z + t) = e z :=
      isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
        (fun v hv => (he v (hBall v hv).2).differentiableAt.differentiableWithinAt)
        (fun v hv => (hBall v hv).1) ht (mem_ball_self hr)
    have hEq : z + t = z := e.injOn (hBall _ ht).2 hz hConst
    have htZero : t = 0 := add_left_cancel (hEq.trans (add_zero z).symm)
    have hcast : ((r / 2 : ℝ) : ℂ) = 0 := htZero
    have hReal : r / 2 = 0 := Complex.ofReal_eq_zero.mp hcast
    exact False.elim ((half_pos hr).ne' hReal)
  · exact hne

/-- A holomorphic open partial homeomorphism has a holomorphic actual inverse.
Removability gives analyticity at the center of each punctured neighborhood. -/
theorem holomorphic_chart_inverse (e : OpenPartialHomeomorph ℂ ℂ)
    (he : AnalyticOnNhd ℂ e e.source) :
    AnalyticOnNhd ℂ e.symm e.target := by
  intro w hw
  let z := e.symm w
  have hz : z ∈ e.source := e.map_target hw
  have hDeriv : ∀ᶠ u in 𝓝 z, u ≠ z → deriv e u ≠ 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp (eventually_deriv_ne_zero e he hz)]
      with u hu hne
    exact hu (by simpa only [mem_compl_iff, mem_singleton_iff] using hne)
  have hCont : Tendsto e.symm (𝓝 w) (𝓝 z) := e.continuousAt_symm hw
  have hPull : ∀ᶠ v in 𝓝 w, e.symm v ≠ z → deriv e (e.symm v) ≠ 0 :=
    hCont.eventually hDeriv
  have hTarget : ∀ᶠ v in 𝓝 w, v ∈ e.target := e.open_target.mem_nhds hw
  have hPunctured : ∀ᶠ v in 𝓝[≠] w, DifferentiableAt ℂ e.symm v := by
    filter_upwards [hTarget.filter_mono nhdsWithin_le_nhds,
      hPull.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with v hv hd hne
    have hinj : e.symm v ≠ z := by
      intro h
      have hvw : v = w := e.symm.injOn hv hw h
      exact hne (mem_singleton_iff.mpr hvw)
    have hRight : ∀ᶠ u in 𝓝 v, e (e.symm u) = u := by
      filter_upwards [e.open_target.mem_nhds hv] with u hu using e.right_inv hu
    exact (HasDerivAt.of_local_left_inverse (e.continuousAt_symm hv)
      (he _ (e.map_target hv)).differentiableAt.hasDerivAt (hd hinj) hRight).differentiableAt
  exact Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    hPunctured (e.continuousAt_symm hw)

/-- Differentiating the inverse identity gives a nonzero complex derivative
of the original holomorphic chart at each source point. -/
theorem deriv_ne_zero_of_holomorphic (e : OpenPartialHomeomorph ℂ ℂ)
    (he : AnalyticOnNhd ℂ e e.source) {z : ℂ} (hz : z ∈ e.source) : deriv e z ≠ 0 := by
  have hLeft : (e.symm : ℂ → ℂ) ∘ e =ᶠ[𝓝 z] id := by
    filter_upwards [e.open_source.mem_nhds hz] with v hv using e.left_inv hv
  have hi := holomorphic_chart_inverse e he (e z) (e.map_source hz)
  have hD := (hi.differentiableAt.hasDerivAt.comp z
    (he z hz).differentiableAt.hasDerivAt).deriv
  intro hzero
  rw [hLeft.deriv_eq, deriv_id, hzero, mul_zero] at hD
  exact one_ne_zero hD

end Bolza.NativeMemberHolomorphicInverse

#print axioms Bolza.NativeMemberHolomorphicInverse.holomorphic_chart_inverse
#print axioms Bolza.NativeMemberHolomorphicInverse.deriv_ne_zero_of_holomorphic
