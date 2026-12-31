/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityChartFields
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.LocalMaximalityChartAction
open Topology Set Bundle
open scoped Manifold ContDiff
open LocalMaximalityChartFields
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
/-- Smooth variable coordinate inputs give actual smooth tangent sections on the open source. -/
theorem variable_field_regular (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
    (f : M → ℂ) (p : M) (hp : p∈c.source)
    (hf : letI := ThinPartRealModel.chartedSpace M
      letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
      ContMDiffAt P C ∞ f p) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    ContMDiffAt P (P).tangent ∞ (fun q => (⟨q,field c (f q) q⟩ : TangentBundle P M)) p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  have hre : ContMDiffAt P IR ∞ (fun q => (f q).re) p :=
    Complex.reCLM.contDiff.contMDiff.contMDiffAt.comp p hf
  have him : ContMDiffAt P IR ∞ (fun q => (f q).im) p :=
    Complex.imCLM.contDiff.contMDiff.contMDiffAt.comp p hf
  have H := (hre.smul_section (field_regular c hc 1 p hp)).add_section
    (him.smul_section (field_regular c hc Complex.I p hp))
  apply H.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  apply congrArg (fun t : TangentSpace P q => (⟨q,t⟩ : TangentBundle P M))
  change field c (f q) q=(f q).re • field c 1 q+(f q).im • field c Complex.I q
  simpa only [field_forward c hc (f q) q hq] using field_span c hc q hq (field c (f q) q)
end Bolza.LocalMaximalityChartAction
run_cmd do
  let n := ``Bolza.LocalMaximalityChartAction.variable_field_regular
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
