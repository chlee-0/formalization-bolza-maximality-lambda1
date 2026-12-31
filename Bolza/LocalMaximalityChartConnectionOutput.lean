/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityChartConnectionFields
public import Bolza.LocalMaximalityChartDifferentiable
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityChartConnectionOutput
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
variable (c : OpenPartialHomeomorph M ℂ) (hc : c∈atlas ℂ M) (R : ℂ → ℝ)
  (hR : ContDiffOn ℝ ∞ R c.target) (hpos : ∀ z∈c.target,0<R z)
  (hm : letI := ThinPartRealModel.chartedSpace M
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    ∀ p∈c.source,∀ v w : ℂ,inner ℝ (field c v p) (field c w p)=R (c p)*inner ℝ v w)
include hg hc hR hpos hm in
/-- Actual coordinate connection outputs admit every pointwise differentiable direction field. -/
theorem direction_regular (p : M) (hp : p∈c.source) (v : ℂ) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    letI := hg
    ∀ (Y : (q : M) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,
        ThinPartConnectionTransport.connection M (field c v) q (Y q)⟩ : TangentBundle P M)) p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := hg
  intro Y hY
  have hy := LocalMaximalityChartDifferentiable.coordinates_differentiable c hc p hp Y hY
  have hy0 : MDifferentiableAt P IR (fun q => (mfderiv P C c q (Y q)).re) p :=
    Complex.reCLM.differentiableAt.mdifferentiableAt.comp p hy
  have hy1 : MDifferentiableAt P IR (fun q => (mfderiv P C c q (Y q)).im) p :=
    Complex.imCLM.differentiableAt.mdifferentiableAt.comp p hy
  have h0 := (LocalMaximalityChartKoszul.connection_regular hg c hc R hR hm hpos p hp 1 v).mdifferentiableAt (by simp)
  have h1 := (LocalMaximalityChartKoszul.connection_regular hg c hc R hR hm hpos p hp Complex.I v).mdifferentiableAt (by simp)
  have H := mdifferentiableAt_add_section (hy0.smul_section h0) (hy1.smul_section h1)
  apply H.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  apply congrArg (fun w : TangentSpace P q => (⟨q,w⟩ : TangentBundle P M))
  change ThinPartConnectionTransport.connection M (field c v) q (Y q)=_
  conv_lhs => rw [field_span c hc q hq (Y q)]
  rw [map_add,map_smul,map_smul]
  rfl

include hg hc hR hpos hm in
/-- Actual Leibniz derives inner-output admission for smooth scalar components and a differentiable direction germ. -/
theorem output_regular (f g : ℂ → ℝ) (hf : ContDiffOn ℝ ∞ f c.target)
    (hgd : ContDiffOn ℝ ∞ g c.target) (p : M) (hp : p∈c.source) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    letI := hg
    ∀ (Y : (q : M) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,
        ThinPartConnectionTransport.connection M
          (fun r => f (c r) • field c 1 r+g (c r) • field c Complex.I r) q (Y q)⟩ : TangentBundle P M)) p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := hg
  intro Y hY
  have hd := (chart_regular c hc p hp).of_le (show (∞ : ℕ∞ω)≤ω by simp)
  have hy := LocalMaximalityChartDifferentiable.coordinates_differentiable c hc p hp Y hY
  have hs (a : ℂ → ℝ) (ha : ContDiffOn ℝ ∞ a c.target) :
      MDifferentiableAt P IR (fun q => a (c q)) p :=
    (((ha _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).contMDiffAt.comp p hd).mdifferentiableAt (by simp)
  have hds (a : ℂ → ℝ) (ha : ContDiffOn ℝ ∞ a c.target) :
      MDifferentiableAt P IR (fun q => fderiv ℝ a (c q) (mfderiv P C c q (Y q))) p := by
    have hD : ContDiffOn ℝ ∞ (fderiv ℝ a) c.target :=
      ha.fderiv_of_isOpen c.open_target (by simp)
    have hDp := ((hD _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).contMDiffAt.comp p hd
    exact (hDp.mdifferentiableAt (by simp)).clm_apply hy
  have H := mdifferentiableAt_add_section
    (mdifferentiableAt_add_section
      ((hs f hf).smul_section (direction_regular hg c hc R hR hpos hm p hp 1 Y hY))
      ((hs g hgd).smul_section (direction_regular hg c hc R hR hpos hm p hp Complex.I Y hY)))
    (mdifferentiableAt_add_section
      ((hds f hf).smul_section ((field_regular c hc 1 p hp).mdifferentiableAt (by simp)))
      ((hds g hgd).smul_section ((field_regular c hc Complex.I p hp).mdifferentiableAt (by simp))))
  apply H.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  apply congrArg (fun w : TangentSpace P q => (⟨q,w⟩ : TangentBundle P M))
  have hff := ((hf _ (c.map_source hq)).contDiffAt (c.open_target.mem_nhds (c.map_source hq))).differentiableAt (by simp)
  have hgg := ((hgd _ (c.map_source hq)).contDiffAt (c.open_target.mem_nhds (c.map_source hq))).differentiableAt (by simp)
  have he := LocalMaximalityChartConnectionFields.connection_components hg c hc f g q hq hff hgg
    (show ℂ from mfderiv P C c q (Y q))
  rw [field_left c hc q hq] at he
  exact he.trans (by simp only [Pi.add_apply,Pi.smul_apply]; abel)
include hg hc hR hpos hm in
/-- A smooth complex chart input has actual differentiable inner connection outputs along every differentiable direction germ. -/
theorem chart_output_regular (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f c.target)
    (p : M) (hp : p∈c.source) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    letI := hg
    ∀ (Y : (q : M) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P M)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,
        ThinPartConnectionTransport.connection M (fun r => field c (f (c r)) r) q (Y q)⟩ : TangentBundle P M)) p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := hg
  intro Y hY
  have hre : ContDiffOn ℝ ∞ (fun z => (f z).re) c.target :=
    Complex.reCLM.contDiff.comp_contDiffOn hf
  have him : ContDiffOn ℝ ∞ (fun z => (f z).im) c.target :=
    Complex.imCLM.contDiff.comp_contDiffOn hf
  have H := output_regular hg c hc R hR hpos hm _ _ hre him p hp Y hY
  apply H.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  apply congrArg (fun w : TangentSpace P q => (⟨q,w⟩ : TangentBundle P M))
  have hs (a : ℂ → ℝ) (ha : ContDiffOn ℝ ∞ a c.target) :
      MDifferentiableAt P IR (fun r => a (c r)) q :=
    (((ha _ (c.map_source hq)).contDiffAt (c.open_target.mem_nhds (c.map_source hq))).contMDiffAt.comp q
      ((chart_regular c hc q hq).of_le (by simp))).mdifferentiableAt (by simp)
  have hZ := mdifferentiableAt_add_section
    ((hs _ hre).smul_section ((field_regular c hc 1 q hq).mdifferentiableAt (by simp)))
    ((hs _ him).smul_section ((field_regular c hc Complex.I q hq).mdifferentiableAt (by simp)))
  have he : ∀ᶠ r in 𝓝 q,
      (f (c r)).re • field c 1 r+(f (c r)).im • field c Complex.I r=field c (f (c r)) r := by
    filter_upwards [c.open_source.mem_nhds hq] with r hr
    symm
    simpa only [field_forward c hc (f (c r)) r hr] using field_span c hc r hr (field c (f (c r)) r)
  have hgerm := ThinPartCurvatureLocality.connection_germ hZ he
  exact congrArg (fun L => L (Y q)) hgerm.symm

end Bolza.LocalMaximalityChartConnectionOutput
run_cmd do
  for n in [``Bolza.LocalMaximalityChartConnectionOutput.direction_regular,
      ``Bolza.LocalMaximalityChartConnectionOutput.output_regular,
      ``Bolza.LocalMaximalityChartConnectionOutput.chart_output_regular] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
