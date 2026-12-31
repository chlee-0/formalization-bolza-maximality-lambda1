/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityChartConnectionFields
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityChartCovariantDefect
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
variable (c : OpenPartialHomeomorph M ℂ) (hc : c ∈ atlas ℂ M) (R : ℂ → ℝ)
  (hR : ContDiffOn ℝ ∞ R c.target)
  (hm : letI := ThinPartRealModel.chartedSpace M
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    ∀ p∈c.source,∀ v w : ℂ,inner ℝ (field c v p) (field c w p)=R (c p)*inner ℝ v w)
include hg hc hR hm in
/-- The uncancelled actual covariant curl in the conformal coordinate frame.
The unit action is a neighborhood identity, not a desired derivative identity. -/
theorem coordinate_curl
    (B : letI := ThinPartRealModel.chartedSpace M
      (q : M) → TangentSpace P q →L[ℝ] TangentSpace P q)
    (a b : ℂ → ℝ)
    (hunits : letI := ThinPartRealModel.chartedSpace M
      ∀ q∈c.source,
        B q (field c 1 q)=a (c q) • field c 1 q+b (c q) • field c Complex.I q ∧
        B q (field c Complex.I q)=b (c q) • field c 1 q-a (c q) • field c Complex.I q)
    (p : M) (hp : p∈c.source) (hpos : 0<R (c p))
    (ha : DifferentiableAt ℝ a (c p)) (hb : DifferentiableAt ℝ b (c p)) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    letI := hg
    let E0 := field c 1
    let E1 := field c Complex.I
    let u := fderiv ℝ R (c p) 1/(2*R (c p))
    let v := fderiv ℝ R (c p) Complex.I/(2*R (c p))
    ThinPartConnectionTransport.connection M (fun q => B q (E1 q)) p (E0 p)-
      ThinPartConnectionTransport.connection M (fun q => B q (E0 q)) p (E1 p)=
      (fderiv ℝ b (c p) 1-fderiv ℝ a (c p) Complex.I+2*u*b (c p)-2*v*a (c p)) • E0 p+
      (-fderiv ℝ a (c p) 1-fderiv ℝ b (c p) Complex.I-2*u*a (c p)-2*v*b (c p)) • E1 p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := hg
  have hdiff (f g : ℂ → ℝ) (hf : DifferentiableAt ℝ f (c p)) (hg' : DifferentiableAt ℝ g (c p)) :
      MDifferentiableAt P (P).tangent
        (fun q => (⟨q,f (c q) • field c 1 q+g (c q) • field c Complex.I q⟩ : TangentBundle P M)) p := by
    have hd := (chart_regular c hc p hp).mdifferentiableAt (by simp)
    have h0 := (field_regular c hc 1 p hp).mdifferentiableAt (by simp)
    have h1 := (field_regular c hc Complex.I p hp).mdifferentiableAt (by simp)
    exact mdifferentiableAt_add_section
      ((hf.mdifferentiableAt.comp p hd).smul_section h0)
      ((hg'.mdifferentiableAt.comp p hd).smul_section h1)
  have he0 := Bolza.ThinPartCurvatureLocality.connection_germ (hdiff a b ha hb) (show
      ∀ᶠ q in 𝓝 p,a (c q) • field c 1 q+b (c q) • field c Complex.I q=B q (field c 1 q) from by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact (hunits q hq).1.symm)
  have he1 := Bolza.ThinPartCurvatureLocality.connection_germ (hdiff b (fun z => -a z) hb ha.neg) (show
      ∀ᶠ q in 𝓝 p,b (c q) • field c 1 q+(-a (c q)) • field c Complex.I q=B q (field c Complex.I q) from by
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    simpa only [sub_eq_add_neg,neg_smul] using (hunits q hq).2.symm)
  dsimp only
  rw [←he1,←he0,
    LocalMaximalityChartConnectionFields.connection_components hg c hc b (fun z => -a z) p hp hb ha.neg 1,
    LocalMaximalityChartConnectionFields.connection_components hg c hc a b p hp ha hb Complex.I]
  obtain ⟨h00,h01,h10,h11⟩ := LocalMaximalityChartKoszul.unit_connection hg c hc R hR hm p hp hpos
  rw [h00,h01,h10,h11]
  have hn : fderiv ℝ (fun z => -a z) (c p)= -(fderiv ℝ a (c p)) :=
    (ha.hasFDerivAt.neg).fderiv
  rw [hn]
  simp only [IsNegApply.neg_apply]
  module
end Bolza.LocalMaximalityChartCovariantDefect
run_cmd do
  let n := ``Bolza.LocalMaximalityChartCovariantDefect.coordinate_curl
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
