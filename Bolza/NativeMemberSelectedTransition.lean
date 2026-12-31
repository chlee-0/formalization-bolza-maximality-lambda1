/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberMRMTWeakGradient
import Bolza.NativeMemberWeyl
import Bolza.NativeMemberHolomorphicInverse
import Bolza.NativeMemberBeltramiComposition

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Bolza.NativeMemberSelectedTransition

open Complex Filter GluedCurve MeasureTheory Set WPNativeBolzaEvaluation
open NativeMemberCoverBers NativeMemberCoverBersChart WPNativeBeltramiDifferential
open scoped ContDiff Topology

/-- The transition from a comparison chart to the image of the selected solution. -/
def transition (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1)
    (ψ : OpenPartialHomeomorph ℂ ℂ) : OpenPartialHomeomorph ℂ ℂ :=
  ψ.symm.trans (memberSolution G x y hSB hsmall).toOpenPartialHomeomorph

/-- On a comparison patch for the literal member coefficient, the transition
and its actual inverse are holomorphic and the forward derivative is nonzero. -/
theorem analytic_transition (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1)
    (ψ : OpenPartialHomeomorph ℂ ℂ)
    (hSmooth : ∀ z ∈ ψ.source, ContDiffAt ℝ ∞ ψ z)
    (hJacobian : ∀ z ∈ ψ.source, 0 < realDet (fderiv ℝ ψ z))
    (hBeltrami : ∀ z ∈ ψ.source,
      antiPart (fderiv ℝ ψ z) = memberCoefficient G x y hSB z * linearPart (fderiv ℝ ψ z)) :
    let e := transition G x y hSB hsmall ψ
    e.source = ψ.target ∧ AnalyticOnNhd ℂ e e.source ∧
      AnalyticOnNhd ℂ e.symm e.target ∧ ∀ w ∈ e.source, deriv e w ≠ 0 := by
  let f := memberSolutionMap G x y hSB hsmall
  let e := transition G x y hSB hsmall ψ
  have hSource : e.source = ψ.target := by
    simp [e, transition, OpenPartialHomeomorph.trans_source]
  have hContinuous : ContinuousOn f ψ.source :=
    (member_solution_spec G x y hSB hsmall).1.1.1.continuous.continuousOn
  obtain ⟨gx, gy, hGrad, hx, hy, hWeak⟩ :=
    NativeMemberMRMTWeakGradient.member_solution_weak_gradient G x y hSB hsmall
  have hPatch : RiemannDynamics.HasWeakGradient gx gy f ψ.source :=
    ⟨hGrad.1.mono (subset_univ _), hGrad.2.mono (subset_univ _)⟩
  have hAnalytic : AnalyticOnNhd ℂ e e.source := by
    rw [hSource]
    change AnalyticOnNhd ℂ (f ∘ ψ.symm) ψ.target
    exact NativeMemberWeyl.analyticOnNhd_transition_of_weak_beltrami ψ f
      (memberCoefficient G x y hSB) gx gy hContinuous hSmooth hJacobian hBeltrami
      hPatch (hx.locallyIntegrableOn ψ.source) (hy.locallyIntegrableOn ψ.source)
      (hWeak.filter_mono (ae_mono Measure.restrict_le_self))
  exact ⟨hSource, hAnalytic,
    NativeMemberHolomorphicInverse.holomorphic_chart_inverse e hAnalytic,
    fun w hw => NativeMemberHolomorphicInverse.deriv_ne_zero_of_holomorphic e hAnalytic hw⟩

/-- A local comparison patch supplies both real-analytic germs of the selected
solution and its pointwise Beltrami equation at the patch center. -/
theorem analytic_solution_at (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1)
    (ψ : OpenPartialHomeomorph ℂ ℂ)
    (hAnalytic : AnalyticOnNhd ℝ ψ ψ.source)
    (hJacobian : ∀ z ∈ ψ.source, 0 < realDet (fderiv ℝ ψ z))
    (hBeltrami : ∀ z ∈ ψ.source,
      antiPart (fderiv ℝ ψ z) = memberCoefficient G x y hSB z * linearPart (fderiv ℝ ψ z))
    (z : ℂ) (hz : z ∈ ψ.source) (hInverseChart : AnalyticAt ℝ ψ.symm (ψ z)) :
    let f := memberSolution G x y hSB hsmall
    AnalyticAt ℝ f z ∧ AnalyticAt ℝ f.symm (f z) ∧
      antiPart (fderiv ℝ f z) = memberCoefficient G x y hSB z * linearPart (fderiv ℝ f z) := by
  let f := memberSolution G x y hSB hsmall
  let e := transition G x y hSB hsmall ψ
  have hPatchSmooth (w : ℂ) (hw : w ∈ ψ.source) : ContDiffAt ℝ ∞ ψ w :=
    (hAnalytic w hw).contDiffAt
  obtain ⟨hSource, hForward, hInverse, _⟩ :=
    analytic_transition G x y hSB hsmall ψ hPatchSmooth hJacobian hBeltrami
  change e.source = ψ.target at hSource
  change AnalyticOnNhd ℂ e e.source at hForward
  change AnalyticOnNhd ℂ e.symm e.target at hInverse
  have hCenterSource : ψ z ∈ e.source := hSource.symm ▸ ψ.map_source hz
  have hForwardEq : ((e : ℂ → ℂ) ∘ ψ) =ᶠ[𝓝 z] f := by
    filter_upwards [ψ.open_source.mem_nhds hz] with w hw
    change f (ψ.symm (ψ w)) = f w
    rw [ψ.left_inv hw]
  have hCenter : e (ψ z) = f z := by
    change f (ψ.symm (ψ z)) = f z
    rw [ψ.left_inv hz]
  have hCenterTarget : f z ∈ e.target := hCenter ▸ e.map_source hCenterSource
  have hInverseCenter : e.symm (f z) = ψ z := by
    rw [← hCenter]
    exact e.left_inv hCenterSource
  have hInverseLocal : ∀ᶠ w in 𝓝 (f z), f.symm w ∈ ψ.source := by
    have hNear : ∀ᶠ w in 𝓝 (f.symm (f z)), w ∈ ψ.source :=
      ψ.open_source.mem_nhds (by simpa using hz)
    have hContinuous : Tendsto (f.symm : ℂ → ℂ) (𝓝 (f z)) (𝓝 (f.symm (f z))) :=
      f.symm.continuous.continuousAt
    exact hContinuous.eventually hNear
  have hInverseEq : ((ψ.symm : ℂ → ℂ) ∘ e.symm) =ᶠ[𝓝 (f z)] f.symm := by
    filter_upwards [hInverseLocal] with w hw
    change ψ.symm (ψ (f.symm w)) = f.symm w
    exact ψ.left_inv hw
  have hForwardReal : AnalyticAt ℝ e (ψ z) :=
    (hForward (ψ z) hCenterSource).restrictScalars
  have hInverseReal : AnalyticAt ℝ e.symm (f z) :=
    (hInverse (f z) hCenterTarget).restrictScalars
  have hOuterInverse : AnalyticAt ℝ ψ.symm (e.symm (f z)) := by
    rw [hInverseCenter]
    exact hInverseChart
  have hDerivative : fderiv ℝ ((e : ℂ → ℂ) ∘ ψ) z = fderiv ℝ f z :=
    hForwardEq.fderiv_eq
  have hEquation := (NativeMemberBeltramiComposition.beltrami_postcompose ψ e z
    (memberCoefficient G x y hSB z) (fderiv ℝ ψ z)
    (hAnalytic z hz).differentiableAt.hasFDerivAt
    (hForward (ψ z) hCenterSource).differentiableAt (hBeltrami z hz)).2
  rw [hDerivative] at hEquation
  exact ⟨(hForwardReal.comp (hAnalytic z hz)).congr hForwardEq,
    (hOuterInverse.comp hInverseReal).congr hInverseEq, hEquation⟩

end Bolza.NativeMemberSelectedTransition
