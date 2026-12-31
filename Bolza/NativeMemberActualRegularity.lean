/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberComparisonChart
import Bolza.NativeMemberImageChartTransport
import Bolza.NativeMemberSelectedTransition

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

namespace Bolza.NativeMemberActualRegularity

open Complex GluedCurve WPNativeBeltramiDifferential WPNativeBolzaEvaluation
open NativeMemberCoverBers NativeMemberCoverBersChart
open WPNativeQuadraticPullback (upperExpression)
open scoped ContDiff Manifold UpperHalfPlane

local notation "CR" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, ThinPartFermi.Plane)

/-- The concrete comparison patch gives the selected solution germs and its
pointwise equation at every point of the upper half-plane. -/
theorem selected_solution_germs (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    let f := memberSolution G x y hSB hsmall
    ∀ z : ℍ, AnalyticAt ℝ f (z : ℂ) ∧ AnalyticAt ℝ f.symm (f (z : ℂ)) ∧
      antiPart (fderiv ℝ f (z : ℂ)) =
        memberCoefficient G x y hSB (z : ℂ) * linearPart (fderiv ℝ f (z : ℂ)) := by
  dsimp only
  intro z
  obtain ⟨ψ, hz, _, hAnalytic, hInverse, hChart⟩ :=
    NativeMemberComparisonChart.exists_member_chart_patch G x y hSB hsmall z
  exact NativeMemberSelectedTransition.analytic_solution_at G x y hSB hsmall ψ
    hAnalytic (fun w hw => (hChart w hw).2) (fun w hw => (hChart w hw).1) (z : ℂ) hz hInverse

/-- The reparametrization on the half-plane has both plane germs and the
literal pointwise coefficient used by the native member. -/
theorem selected_reparametrization_germs (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    let U := memberReparametrize G x y hSB hsmall
    ∀ z : ℍ, AnalyticAt ℝ (upperExpression U) (z : ℂ) ∧
      AnalyticAt ℝ (upperExpression U.symm) (z : ℂ) ∧
      antiPart (fderiv ℝ (upperExpression U) (z : ℂ)) =
        memberCoefficient G x y hSB (z : ℂ) * linearPart (fderiv ℝ (upperExpression U) (z : ℂ)) :=
  NativeMemberImageChartTransport.reparametrization_germs G x y hSB hsmall
    (selected_solution_germs G x y hSB hsmall)

/-- The selected marked projection supplies the local-diffeomorphism field
in the exact real atlas used by the native member cover. -/
theorem selected_projection_localDiffeomorph (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph CR P ω (memberProjection G x y hSB hsmall) := by
  let U := memberReparametrize G x y hSB hsmall
  have h := selected_reparametrization_germs G x y hSB hsmall
  exact NativeMemberImageChartTransport.marked_projection_localDiffeomorph G U
    (fun z => (h z).1) (fun z => (h z).2.1)

end Bolza.NativeMemberActualRegularity
