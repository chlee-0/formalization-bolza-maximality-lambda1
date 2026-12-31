/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeChamberWalls
public import Bolza.ThinPartStereographicDerivatives
import Bolza.ThinPartConformalEnergy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! The native coordinate gradient trace in a first-copy graph chart. -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.NativeConeMeanGraphTrace

open Bundle GluedCurve CurveAtlas Filter Topology
open scoped BigOperators Bundle ContDiff InnerProductSpace Manifold
open ThinPartFermi (Plane)
open ThinPartCertificateFactors (sphere)
open ThinPartStereographicDerivatives (dx dy roundCoefficient)
open NativeChamberWalls (Unbranched graphChart Jw)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)
local notation "Φ" => ThinPartRealModel.coordinates
local notation "crd" => SphereGeneratorAction.coordinates
local notation "ex" => ((1, 0) : Plane)
local notation "ey" => ((0, 1) : Plane)

set_option backward.isDefEq.respectTransparency false in
/-- In the round chart, the two partial derivatives contribute twice its metric coefficient. -/
theorem stereo_energy (p : Plane) :
    (∑ i : Fin 3, ((dx p i) ^ 2 + (dy p i) ^ 2)) = 2 * roundCoefficient p := by
  have hs : (∑ i : Fin 3, (sphere p i) ^ 2) = 1 :=
    ThinPartStereographicWalls.stereo_unit ((Φ).symm p)
  calc
    _ = ∑ i : Fin 3, roundCoefficient p * (1 - (sphere p i) ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      simpa only [if_pos rfl, if_true, pow_two] using ThinPartStereographicDerivatives.coordinate_gram p i i
    _ = _ := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hs]
      norm_num [Finset.sum_const] <;> ring

set_option backward.isDefEq.respectTransparency false in
/-- The first-copy graph coordinates give the explicit stereographic partial derivatives. -/
theorem graph_partials (a : Unbranched) (p : Plane) (hp : p ∈ (graphChart a).target)
    (i : Fin 3) :
    fderiv ℝ ((fun y => Jw y i) ∘ (graphChart a).symm) p ex = dx p i ∧
    fderiv ℝ ((fun y => Jw y i) ∘ (graphChart a).symm) p ey = dy p i := by
  have he : ((fun y => Jw y i) ∘ (graphChart a).symm) =ᶠ[𝓝 p] (fun q => sphere q i) := by
    filter_upwards [(graphChart a).open_target.mem_nhds hp] with q hq
    exact congrFun (NativeChamberWalls.graphChart_coord a q hq) i
  let L : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hder := L.hasFDerivAt.comp p (ThinPartStereographicDerivatives.sphere_hasFDerivAt p)
  have hvec := (ThinPartStereographicDerivatives.sphere_hasFDerivAt p).fderiv
  obtain ⟨hx, hy⟩ := ThinPartStereographicDerivatives.sphere_columns p
  rw [he.fderiv_eq]
  change fderiv ℝ (L ∘ sphere) p ex = dx p i ∧ fderiv ℝ (L ∘ sphere) p ey = dy p i
  rw [hder.fderiv]
  change ThinPartStereographicDerivatives.differential p ex i = dx p i ∧
    ThinPartStereographicDerivatives.differential p ey i = dy p i
  rw [hvec] at hx hy
  exact ⟨congrFun hx i, congrFun hy i⟩

variable (G : WPNativeBolzaEvaluation.Geometry)

local notation "gR" => LocalMaximalityModelMetric.bundle (gC := G.metric)
local notation "HG" => LocalMaximalityCurveDensityRegularity.cover_isometry
  G.metric G.projection G.localDiffeo G.pullback

set_option backward.isDefEq.respectTransparency false in
/-- The installed conformal coefficient is the real inverse-chart metric multiplier. -/
theorem graph_metric (a : Unbranched) (z : ℂ)
    (hz : z ∈ (chart false (.graph a.1 a.2)).target) (u v : Plane) :
    letI : RiemannianBundle (fun y : Space => TangentSpace P y) := gR
    let c := chart false (.graph a.1 a.2)
    let d := G.rho false (.graph a.1 a.2) ⟨c.symm z, c.map_target hz⟩
    inner ℝ (mfderiv P P (graphChart a).symm (Φ z) u)
      (mfderiv P P (graphChart a).symm (Φ z) v) = d * (u.1 * v.1 + u.2 * v.2) := by
  letI : RiemannianBundle (fun y : Space => TangentSpace P y) := gR
  let k : Kind := .graph a.1 a.2
  let c := chart false k
  have hy : c.symm z ∈ c.source := c.map_target hz
  have hd := mdifferentiable_of_mem_atlas (I := C) (chart_mem false k)
  have hc (w : ℂ) :
      LocalConformalFrame.coordinates false k (c.symm z) hy (mfderiv C C c.symm z w) = w := by
    have h := congrArg (fun L => L w) (hd.comp_symm_deriv hz)
    exact h
  change inner ℝ (mfderiv P P (c.symm ∘ (Φ).symm) (Φ z) u)
    (mfderiv P P (c.symm ∘ (Φ).symm) (Φ z) v) =
      G.rho false k ⟨c.symm z, hy⟩ * (u.1 * v.1 + u.2 * v.2)
  rw [LocalMaximalityModelAtlas.parameter_inner (gC := G.metric) c.symm z
      (hd.mdifferentiableAt_symm hz) u v,
    G.assembled, FrameChange.assembledMetric_in_chart MeasurableFrame.canonicalCover G.rho
      G.compatible false k (c.symm z) hy, LocalConformalFrame.metric_apply, hc, hc]
  simp [Complex.inner, Complex.mul_re, ThinPartRealModel.coordinates,
    Complex.equivRealProdCLM_symm_apply] <;> ring <;> simp

set_option backward.isDefEq.respectTransparency false in
/-- The gradient trace agrees in the two coordinate orders. -/
theorem trace_order (y : Space) :
    letI : RiemannianBundle (fun q : Space => TangentSpace P q) := gR
    ThinPartChamberBudgets.energyDensity G.group G.disjoint G.quotient (fun i q => Jw q i) y =
      ThinPartChamberBudgets.energyDensity G.group G.disjoint G.quotient (fun i q => crd q i) y := by
  letI : RiemannianBundle (fun q : Space => TangentSpace P q) := gR
  have hperm (i : Fin 3) : NativeChamberWalls.perm i = NativeChamberLabels.cyc.symm i := by
    fin_cases i <;> rfl
  unfold ThinPartChamberBudgets.energyDensity
  simp only [Jw, hperm]
  exact Equiv.sum_comp NativeChamberLabels.cyc.symm
    (fun i : Fin 3 => (@norm (TangentSpace P y) _
      (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient (fun q => crd q i) y)) ^ 2)

set_option backward.isDefEq.respectTransparency false in
/-- The native coordinate trace times the native conformal coefficient is twice
the round coefficient on every first-copy graph chart. -/
theorem graph_trace (a : Unbranched) (z : ℂ)
    (hz : z ∈ (chart false (.graph a.1 a.2)).target) :
    letI : RiemannianBundle (fun y : Space => TangentSpace P y) := gR
    let c := chart false (.graph a.1 a.2)
    let d := G.rho false (.graph a.1 a.2) ⟨c.symm z, c.map_target hz⟩
    d * ThinPartChamberBudgets.energyDensity G.group G.disjoint G.quotient
      (fun i q => crd q i) (c.symm z) = 2 * roundCoefficient (Φ z) := by
  letI : RiemannianBundle (fun y : Space => TangentSpace P y) := gR
  letI : CompactSpace Space := CurveTopology.compact_space
  let c := chart false (.graph a.1 a.2)
  let p := Φ z
  let d := G.rho false (.graph a.1 a.2) ⟨c.symm z, c.map_target hz⟩
  have hp : p ∈ (graphChart a).target := by
    rw [graphChart, ThinPartRealModel.chart_target]
    exact ⟨z, hz, rfl⟩
  have hy : (graphChart a).symm p = c.symm z := by
    change c.symm ((Φ).symm (Φ z)) = c.symm z
    rw [ContinuousLinearEquiv.symm_apply_apply]
  have hweighted (i : Fin 3) :
      d * (@norm (TangentSpace P ((graphChart a).symm p)) _
        (ThinPartSourceSmooth.gradient G.group G.disjoint G.quotient
          (fun y => Jw y i) ((graphChart a).symm p))) ^ 2 = (dx p i) ^ 2 + (dy p i) ^ 2 := by
    have h := ThinPartConformalEnergy.weighted_energy G.group G.disjoint G.projection G.quotient
      G.projection_eq G.localDiffeo HG (graphChart a) (NativeChamberWalls.graphChart_mem a)
      (fun y => Jw y i)
      ((ThinPartRealModel.scalar_analytic _ (VectorTrial.coordinates_analytic
        (NativeChamberWalls.perm i))).of_le le_top)
      p hp d (fun u v => graph_metric G a z hz u v)
    obtain ⟨hx, hx'⟩ := graph_partials a p hp i
    rw [hx, hx'] at h
    exact h
  have hsum : d * ThinPartChamberBudgets.energyDensity G.group G.disjoint G.quotient
      (fun i q => Jw q i) ((graphChart a).symm p) = 2 * roundCoefficient p := by
    unfold ThinPartChamberBudgets.energyDensity
    rw [Finset.mul_sum]
    exact (Finset.sum_congr rfl fun i _ => hweighted i).trans (stereo_energy p)
  rw [trace_order G, hy] at hsum
  exact hsum

end Bolza.NativeConeMeanGraphTrace

#print axioms Bolza.NativeConeMeanGraphTrace.stereo_energy
#print axioms Bolza.NativeConeMeanGraphTrace.graph_partials
#print axioms Bolza.NativeConeMeanGraphTrace.graph_metric
#print axioms Bolza.NativeConeMeanGraphTrace.trace_order
#print axioms Bolza.NativeConeMeanGraphTrace.graph_trace
