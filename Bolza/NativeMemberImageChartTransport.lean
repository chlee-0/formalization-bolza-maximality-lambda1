/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberCoverBersChart
import Bolza.NativeMemberBeltramiComposition

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Bolza.NativeMemberImageChartTransport

open Complex Filter GluedCurve Set
open NativeMemberCoverBers NativeMemberCoverBersChart
open WPNativeBeltramiDifferential WPNativeBolzaEvaluation
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open scoped ContDiff Manifold Topology UpperHalfPlane

local notation "CC" => 𝓘(ℂ, ℂ)
local notation "CR" => 𝓘(ℝ, ℂ)

private def chartPlane (f : ℂ ≃ₜ ℂ) (w : ℂ) : ℂ :=
  (imageChart f (UpperHalfPlane.ofComplex w) : ℂ)

private def inverseChartPlane (f : ℂ ≃ₜ ℂ) (w : ℂ) : ℂ := by
  classical
  exact if hw : w ∈ (solutionDomain f : Set ℂ) then ((imageChart f).symm ⟨w, hw⟩ : ℂ)
    else 0

private theorem inverseChartPlane_apply (f : ℂ ≃ₜ ℂ) (w : solutionDomain f) :
    inverseChartPlane f (w : ℂ) = ((imageChart f).symm w : ℂ) := by
  unfold inverseChartPlane
  split
  · rfl
  · rename_i h
    exact (h w.property).elim

private theorem chartPlane_analytic (f : ℂ ≃ₜ ℂ) (z : ℍ) :
    AnalyticAt ℂ (chartPlane f) (z : ℂ) := by
  have hVal : ContMDiff CC CC ω (fun w : solutionDomain f => (w : ℂ)) :=
    contMDiff_subtype_val
  have h : ContMDiffAt CC CC ω (fun u : ℍ => (imageChart f u : ℂ)) z :=
    (hVal (imageChart f z)).comp z ((imageChart f).contMDiff z)
  exact (UpperHalfPlane.contMDiffAt_iff.mp h).analyticAt

private theorem inverseChartPlane_analytic (f : ℂ ≃ₜ ℂ) (w : solutionDomain f) :
    AnalyticAt ℂ (inverseChartPlane f) (w : ℂ) := by
  have h : ContMDiffAt CC CC ω (fun u : solutionDomain f => ((imageChart f).symm u : ℂ)) w :=
    (UpperHalfPlane.contMDiff_coe ((imageChart f).symm w)).comp w ((imageChart f).symm.contMDiff w)
  have hRes : ContMDiffAt CC CC ω (fun u : solutionDomain f => inverseChartPlane f (u : ℂ)) w :=
    by simpa only [inverseChartPlane_apply] using h
  exact (contMDiffAt_iff_contDiffAt.mp (contMDiffAt_subtype_iff.mp hRes)).analyticAt

private theorem eventually_upper (z : ℍ) :
    ∀ᶠ w in 𝓝 (z : ℂ), 0 < w.im :=
  (isOpen_lt continuous_const Complex.continuous_im).mem_nhds z.im_pos

/-- Transport the analytic germs and the literal Beltrami equation of the
selected solution through the chosen conformal chart of its image. -/
theorem reparametrization_germs (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1)
    (hSolution :
      let f := memberSolution G x y hSB hsmall
      ∀ z : ℍ, AnalyticAt ℝ f (z : ℂ) ∧ AnalyticAt ℝ f.symm (f (z : ℂ)) ∧
        antiPart (fderiv ℝ f (z : ℂ)) =
          memberCoefficient G x y hSB (z : ℂ) * linearPart (fderiv ℝ f (z : ℂ))) :
    let U := memberReparametrize G x y hSB hsmall
    ∀ z : ℍ, AnalyticAt ℝ (upperExpression U) (z : ℂ) ∧
      AnalyticAt ℝ (upperExpression U.symm) (z : ℂ) ∧
      antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
        memberCoefficient G x y hSB (z : ℂ) * linearPart (fderiv ℝ (upperExpression U) (z : ℂ)) := by
  let f := memberSolution G x y hSB hsmall
  let U := memberReparametrize G x y hSB hsmall
  change ∀ z : ℍ, AnalyticAt ℝ (upperExpression U) (z : ℂ) ∧
      AnalyticAt ℝ (upperExpression U.symm) (z : ℂ) ∧
      antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
        memberCoefficient G x y hSB (z : ℂ) * linearPart (fderiv ℝ (upperExpression U) (z : ℂ))
  intro z
  have hForward : inverseChartPlane f ∘ (f : ℂ → ℂ) =ᶠ[𝓝 (z : ℂ)] upperExpression U := by
    filter_upwards [eventually_upper z] with w hw
    let u : ℍ := ⟨w, hw⟩
    change (inverseChartPlane f ∘ (f : ℂ → ℂ)) (u : ℂ) = upperExpression U (u : ℂ)
    rw [upperExpression_apply]
    exact inverseChartPlane_apply f (upperImage f u)
  have hInverse : (f.symm : ℂ → ℂ) ∘ chartPlane f = upperExpression U.symm := rfl
  have hChart : AnalyticAt ℂ (inverseChartPlane f) (f (z : ℂ)) :=
    inverseChartPlane_analytic f (upperImage f z)
  have hChartReal : AnalyticAt ℝ (inverseChartPlane f) (f (z : ℂ)) := hChart.restrictScalars
  have hChartPlaneReal : AnalyticAt ℝ (chartPlane f) (z : ℂ) :=
    (chartPlane_analytic f z).restrictScalars
  have hInverseBase : f (U.symm z : ℂ) = chartPlane f (z : ℂ) := by
    unfold chartPlane
    rw [UpperHalfPlane.ofComplex_apply]
    change f (f.symm (imageChart f z : ℂ)) = _
    exact f.apply_symm_apply _
  have hInverseSolution : AnalyticAt ℝ f.symm (chartPlane f (z : ℂ)) :=
    hInverseBase ▸ (hSolution (U.symm z)).2.1
  have hEquation := (NativeMemberBeltramiComposition.beltrami_postcompose f (inverseChartPlane f)
    (z : ℂ) (memberCoefficient G x y hSB (z : ℂ)) (fderiv ℝ f (z : ℂ))
    (hSolution z).1.differentiableAt.hasFDerivAt hChart.differentiableAt (hSolution z).2.2).2
  rw [hForward.fderiv_eq] at hEquation
  exact ⟨(hChartReal.comp (hSolution z).1).congr hForward,
    hInverse ▸ hInverseSolution.comp hChartPlaneReal, hEquation⟩

/-- Real-analytic plane germs give an analytic map in the upper-half-plane atlas. -/
theorem contMDiff_of_upper_germs (F : ℍ → ℍ)
    (hF : ∀ z : ℍ, AnalyticAt ℝ (upperExpression F) (z : ℂ)) :
    ContMDiff CR CR ω F := by
  have hExpression : upperExpression F ∘ ((↑) : ℍ → ℂ) =
      ((↑) : ℍ → ℂ) ∘ F := funext (upperExpression_apply F)
  have hVal : ContMDiff CR CR ω (((↑) : ℍ → ℂ) ∘ F) := by
    intro z
    have hPlane : ContMDiffAt CR CR ω (upperExpression F) (z : ℂ) :=
      contMDiffAt_iff_contDiffAt.mpr (hF z).contDiffAt
    rw [← hExpression]
    exact hPlane.comp z (ThinPartFermiCovering.coe_analytic z)
  exact ContMDiff.of_comp_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe hVal

/-- Bundle the exact homeomorphism using its verified plane germs. -/
def upperDiffeomorph (U : ℍ ≃ₜ ℍ)
    (hU : ∀ z : ℍ, AnalyticAt ℝ (upperExpression U) (z : ℂ))
    (hInv : ∀ z : ℍ, AnalyticAt ℝ (upperExpression U.symm) (z : ℂ)) :
    Diffeomorph CR CR ℍ ℍ ω where
  toEquiv := U.toEquiv
  contMDiff_toFun := contMDiff_of_upper_germs U hU
  contMDiff_invFun := contMDiff_of_upper_germs U.symm hInv

/-- The analytic inverse of the exact reparametrization supplies the
local diffeomorphism of the marked projection in the fixed real atlas. -/
theorem marked_projection_localDiffeomorph (G : Geometry) (U : ℍ ≃ₜ ℍ)
    (hU : ∀ z : ℍ, AnalyticAt ℝ (upperExpression U) (z : ℂ))
    (hInv : ∀ z : ℍ, AnalyticAt ℝ (upperExpression U.symm) (z : ℂ)) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph CR 𝓘(ℝ, ThinPartFermi.Plane) ω (G.projection ∘ U.symm) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  change IsLocalDiffeomorph CR 𝓘(ℝ, ThinPartFermi.Plane) ω (G.projection ∘ U.symm)
  intro z
  have hLocal : IsLocalDiffeomorphAt CR CR ω (U.symm : ℍ → ℍ) z :=
    (upperDiffeomorph U hU hInv).symm.isLocalDiffeomorph z
  exact hLocal.comp 𝓘(ℝ, ThinPartFermi.Plane) Space (G.localDiffeo (U.symm z))

end Bolza.NativeMemberImageChartTransport
