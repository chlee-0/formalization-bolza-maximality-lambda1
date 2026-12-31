/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.MeanValue

/-! Analyticity of the inverse of a holomorphic partial homeomorphism of the plane. -/

@[expose] public section

set_option autoImplicit false

namespace Bolza.R2ConformalSphere.PlaneInverse

open Filter Metric Set Topology

private theorem deriv_eventually_ne_zero {e : OpenPartialHomeomorph ℂ ℂ}
    {a : ℂ} (ha : a ∈ e.source) (he : AnalyticAt ℂ e a) :
    ∀ᶠ z in 𝓝[≠] a, deriv e z ≠ 0 := by
  refine he.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
  intro hzero
  have hsource : ∀ᶠ z in 𝓝 a, z ∈ e.source := e.open_source.mem_nhds ha
  have hanalytic : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ e z :=
    (isOpen_analyticAt ℂ e).mem_nhds he
  have hn : ∀ᶠ z in 𝓝 a, z ∈ e.source ∧ AnalyticAt ℂ e z ∧ deriv e z = 0 :=
    hsource.and (hanalytic.and hzero)
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hn
  have hdiff : DifferentiableOn ℂ e (ball a r) :=
    fun z hz => (hball hz).2.1.differentiableAt.differentiableWithinAt
  have heq : EqOn (deriv e) 0 (ball a r) := fun z hz => (hball hz).2.2
  have hmem : ∀ᶠ z in 𝓝[≠] a, z ∈ ball a r :=
    nhdsWithin_le_nhds (ball_mem_nhds a hr)
  letI puncturedNontrivial : NeBot (𝓝[≠] a) := NormedField.nhdsNE_neBot a
  have hne : ∀ᶠ z in 𝓝[≠] a, z ≠ a := self_mem_nhdsWithin
  obtain ⟨z, hz, hza⟩ := (hmem.and hne).exists
  have hea : e z = e a :=
    isOpen_ball.is_const_of_deriv_eq_zero (convex_ball a r).isPreconnected
      hdiff heq hz (mem_ball_self hr)
  exact hza (e.injOn (hball hz).1 ha hea)

/-- The inverse in complex coordinates is holomorphic. The ordinary inverse derivative
formula applies on a punctured neighborhood and continuity removes the exceptional point. -/
theorem analyticAt_symm {e : OpenPartialHomeomorph ℂ ℂ} {a : ℂ}
    (ha : a ∈ e.source) (he : AnalyticAt ℂ e a) :
    AnalyticAt ℂ e.symm (e a) := by
  have ht : e a ∈ e.target := e.map_source ha
  apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    _ (e.continuousAt_symm ht)
  have hreg := eventually_nhdsWithin_iff.mp (deriv_eventually_ne_zero ha he)
  have hanalytic : ∀ᶠ z in 𝓝 a, AnalyticAt ℂ e z :=
    (isOpen_analyticAt ℂ e).mem_nhds he
  refine eventually_nhdsWithin_iff.mpr ?_
  filter_upwards [e.open_target.mem_nhds ht, (e.tendsto_symm ha).eventually hreg,
    (e.tendsto_symm ha).eventually hanalytic] with w hwt hwd hwa
  intro hw
  have hwa' : e.symm w ≠ a := fun h => hw ((e.right_inv hwt).symm.trans (congrArg e h))
  exact (e.hasDerivAt_symm hwt (hwd hwa') hwa.differentiableAt.hasDerivAt).differentiableAt

end Bolza.R2ConformalSphere.PlaneInverse
