/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityChartAction
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityChartDifferentiable
open Topology Set Bundle
open scoped Manifold ContDiff ComplexConjugate
open LocalMaximalityChartFields
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
/-- A merely differentiable variable coordinate input gives an actual differentiable section. -/
theorem variable_field_differentiable (c : OpenPartialHomeomorph M ℂ) (hc : c∈atlas ℂ M)
    (f : M → ℂ) (p : M) (hp : p∈c.source)
    (hf : letI := ThinPartRealModel.chartedSpace M
      letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
      MDifferentiableAt P C f p) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    MDifferentiableAt P (P).tangent (fun q => (⟨q,field c (f q) q⟩ : TangentBundle P M)) p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  have hre : MDifferentiableAt P IR (fun q => (f q).re) p :=
    (Complex.reCLM.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp) |>.comp p hf
  have him : MDifferentiableAt P IR (fun q => (f q).im) p :=
    (Complex.imCLM.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp) |>.comp p hf
  have h1 := (field_regular c hc 1 p hp).mdifferentiableAt (by simp)
  have hi := (field_regular c hc Complex.I p hp).mdifferentiableAt (by simp)
  have H := mdifferentiableAt_add_section (hre.smul_section h1) (him.smul_section hi)
  apply H.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  apply congrArg (fun t : TangentSpace P q => (⟨q,t⟩ : TangentBundle P M))
  change field c (f q) q=(f q).re • field c 1 q+(f q).im • field c Complex.I q
  simpa only [field_forward c hc (f q) q hq] using field_span c hc q hq (field c (f q) q)

/-- The actual forward chart derivative extracts differentiable coordinates of every differentiable field germ. -/
theorem coordinates_differentiable (c : OpenPartialHomeomorph M ℂ) (hc : c∈atlas ℂ M)
    (p : M) (hp : p∈c.source) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    ∀ (Y : (q : M) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P C (fun q => mfderiv P C c q (Y q)) p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  intro Y hY
  have hmap := (chart_regular c hc p hp).contMDiffAt_tangentMap
    (X := (⟨p,Y p⟩ : TangentBundle P M)) (show (1:ℕ∞ω)+1≤ω by simp)
  have H : MDifferentiableAt P (C).tangent
      (fun q => (⟨c q,mfderiv P C c q (Y q)⟩ : TangentBundle C ℂ)) p :=
    (hmap.mdifferentiableAt (by simp)).comp p hY
  simpa only [trivializationAt_model_space_apply] using
    ((mdifferentiableAt_totalSpace _ _).mp H).2

/-- Real differentiable coefficient/conjugation calculus, without a manifold-ring instance. -/
theorem coefficient_field_differentiable (c : OpenPartialHomeomorph M ℂ) (hc : c∈atlas ℂ M)
    (m : M → ℂ) (p : M) (hp : p∈c.source)
    (hm : letI := ThinPartRealModel.chartedSpace M
      letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
      MDifferentiableAt P C m p) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    ∀ (Y : (q : M) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent
        (fun q => (⟨q,field c (m q*conj (show ℂ from mfderiv P C c q (Y q))) q⟩ : TangentBundle P M)) p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  intro Y hY
  have hy := coordinates_differentiable c hc p hp Y hY
  have hconj : MDifferentiableAt P C
      (fun q => conj (show ℂ from mfderiv P C c q (Y q))) p :=
    Complex.conjCLE.toContinuousLinearMap.differentiableAt.mdifferentiableAt.comp p hy
  have hmul : MDifferentiableAt P (𝓘(ℝ,ℂ →L[ℝ] ℂ))
      (fun q => ContinuousLinearMap.mul ℝ ℂ (m q)) p :=
    (ContinuousLinearMap.mul ℝ ℂ).differentiableAt.mdifferentiableAt.comp p hm
  apply variable_field_differentiable c hc _ p hp
  exact hmul.clm_apply hconj

end Bolza.LocalMaximalityChartDifferentiable
run_cmd do
  for n in [``Bolza.LocalMaximalityChartDifferentiable.variable_field_differentiable,
      ``Bolza.LocalMaximalityChartDifferentiable.coordinates_differentiable,
      ``Bolza.LocalMaximalityChartDifferentiable.coefficient_field_differentiable] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
