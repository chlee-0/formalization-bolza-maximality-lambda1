/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityChartKoszul
public import Bolza.ThinPartCurvatureLocality
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityChartConnectionFields
open Topology Set Filter Bundle
open scoped Manifold ContDiff
open LocalMaximalityChartFields
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold C ω M]
  [gC : RiemannianBundle (fun p : M => TangentSpace C p)]
variable (hg : letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  IsContMDiffRiemannianBundle P 1 ThinPartFermi.Plane (fun p : M => TangentSpace P p))
variable (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M)
include hg hc in
/-- Actual Leibniz and chart scalar derivatives for variable coordinate components.
Only pointwise differentiability of the two scalar inputs is required. -/
theorem connection_components (f g : ℂ → ℝ) (p : M) (hp : p∈c.source)
    (hf : DifferentiableAt ℝ f (c p)) (hgd : DifferentiableAt ℝ g (c p)) (v : ℂ) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    letI := hg
    ThinPartConnectionTransport.connection M
      (fun q => f (c q) • field c 1 q+g (c q) • field c Complex.I q) p (field c v p)=
      f (c p) • ThinPartConnectionTransport.connection M (field c 1) p (field c v p)+
      g (c p) • ThinPartConnectionTransport.connection M (field c Complex.I) p (field c v p)+
      fderiv ℝ f (c p) v • field c 1 p+fderiv ℝ g (c p) v • field c Complex.I p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := hg
  have hd := (chart_regular c hc p hp).mdifferentiableAt (by simp)
  have h0 := (field_regular c hc 1 p hp).mdifferentiableAt (by simp)
  have h1 := (field_regular c hc Complex.I p hp).mdifferentiableAt (by simp)
  have hfc : MDifferentiableAt P IR (f ∘ c) p := hf.mdifferentiableAt.comp p hd
  have hgc : MDifferentiableAt P IR (g ∘ c) p := hgd.mdifferentiableAt.comp p hd
  let cov := (ThinPartConnectionTransport.connection M).isCovariantDerivativeOnUniv
  change (ThinPartConnectionTransport.connection M
    ((f ∘ c) • field c 1+(g ∘ c) • field c Complex.I) p) (field c v p)=_
  rw [cov.add (hfc.smul_section h0) (hgc.smul_section h1),cov.leibniz h0 hfc,cov.leibniz h1 hgc]
  simp only [IsAddApply.add_apply,IsSMulApply.smul_apply,
    ContinuousLinearMap.smulRight_apply,Function.comp_apply]
  rw [scalar_derivative c hc f p hp hf v,scalar_derivative c hc g p hp hgd v]
  abel
end Bolza.LocalMaximalityChartConnectionFields
run_cmd do
  let n := ``Bolza.LocalMaximalityChartConnectionFields.connection_components
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
