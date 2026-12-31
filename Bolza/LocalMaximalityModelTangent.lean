/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityModelMetric
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityModelTangent
open Topology MeasureTheory Bundle
open scoped ContDiff Manifold
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]

/-- Continuity belongs to the literal cross-model identity derivative on the total bundle. -/
theorem total_continuous :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    Continuous (fun z : TangentBundle P M =>
      (⟨z.proj,LocalMaximalityModelMetric.tangentEquiv z.proj z.2⟩ : TangentBundle C M)) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  have h : Continuous (tangentMap P C (fun x : M => x)) :=
    ThinPartRealModel.identity_to_complex.continuous_tangentMap (by simp)
  convert h using 1
  funext z
  change (⟨z.proj,LocalMaximalityModelMetric.tangentEquiv z.proj z.2⟩ : TangentBundle C M)=
    ⟨z.proj,mfderiv P C (fun x : M => x) z.proj z.2⟩
  rw [← LocalMaximalityModelMetric.tangentEquiv_coe]
  rfl

variable [MeasurableSpace M]
/-- A Borel real-model field transports through the actual derivative, not a norm identification. -/
theorem section_measurable (V : M → ThinPartFermi.Plane)
    (hV : letI := ThinPartRealModel.chartedSpace M
      letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
      @Measurable M (TangentBundle P M) inferInstance (borel _)
        (fun p => (⟨p,V p⟩ : TangentBundle P M))) :
    @Measurable M (TangentBundle C M) inferInstance (borel _)
      (fun p => (⟨p,(letI := ThinPartRealModel.chartedSpace M
        LocalMaximalityModelMetric.tangentEquiv p (V p))⟩ : TangentBundle C M)) := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI : MeasurableSpace (TangentBundle P M) := borel _
  letI : BorelSpace (TangentBundle P M) := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle C M) := borel _
  letI : BorelSpace (TangentBundle C M) := ⟨rfl⟩
  exact (total_continuous (M := M)).measurable.comp hV
end Bolza.LocalMaximalityModelTangent

run_cmd do
  for n in [``Bolza.LocalMaximalityModelTangent.total_continuous,
      ``Bolza.LocalMaximalityModelTangent.section_measurable] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
