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
set_option maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityChartKoszul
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
    ∀ p ∈ c.source,∀ v w : ℂ,inner ℝ (field c v p) (field c w p)=R (c p)*inner ℝ v w)

include hg hc hR hm in
/-- Actual Koszul pairings on genuine chart neighborhoods. No connection coefficient is supplied. -/
theorem connection_pair (p : M) (hp : p ∈ c.source) (u v w : ℂ) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    letI := hg
    inner ℝ (ThinPartConnectionTransport.connection M (field c v) p (field c u p)) (field c w p)=
      (fderiv ℝ R (c p) u*inner ℝ v w+fderiv ℝ R (c p) v*inner ℝ w u-
        fderiv ℝ R (c p) w*inner ℝ u v)/2 := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := hg
  have hRp : DifferentiableAt ℝ R (c p) :=
    ((hR _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)
  have hd (a b d : ℂ) :
      mvfderiv P (fun q => inner ℝ (field c a q) (field c b q)) p (field c d p)=
        fderiv ℝ R (c p) d*inner ℝ a b := by
    have he : (fun q => inner ℝ (field c a q) (field c b q)) =ᶠ[𝓝 p]
        ((fun z => R z*inner ℝ a b) ∘ c) := by
      filter_upwards [c.open_source.mem_nhds hp] with q hq
      exact hm q hq a b
    have he' : mvfderiv P (fun q => inner ℝ (field c a q) (field c b q)) p=
        mvfderiv P ((fun z => R z*inner ℝ a b) ∘ c) p := by
      have H := he.mfderiv_eq (I := P) (I' := IR)
      apply ContinuousLinearMap.ext
      intro V
      have H' := congrArg (fun L => L V) H
      simpa [mvfderiv,tangentSpaceCast,NormedSpace.fromTangentSpace,tangentSpaceCastModel] using H'
    rw [he',scalar_derivative c hc _ p hp (hRp.mul_const _) d]
    rw [(hRp.hasFDerivAt.mul_const (inner ℝ a b)).fderiv]
    simp
    <;> ring
  have H := (ThinPartConnectionTransport.connection_leviCivita M).apply_eq P
    ((field_regular c hc u p hp).mdifferentiableAt (by simp))
    ((field_regular c hc v p hp).mdifferentiableAt (by simp))
    ((field_regular c hc w p hp).mdifferentiableAt (by simp))
  simpa only [field_bracket c hc _ _ p hp,inner_zero_right,sub_zero,add_zero,hd] using H

include hg hc hR hm in
/-- The complete coordinate connection formula for the actual installed connection. -/
theorem connection_coordinates (p : M) (hp : p ∈ c.source) (hpos : 0<R (c p)) (u v : ℂ) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    letI := hg
    let d := fderiv ℝ R (c p)
    ThinPartConnectionTransport.connection M (field c v) p (field c u p)=
      ((d u*v.re+d v*u.re-d 1*inner ℝ u v)/(2*R (c p))) • field c 1 p+
      ((d u*v.im+d v*u.im-d Complex.I*inner ℝ u v)/(2*R (c p))) • field c Complex.I p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := hg
  dsimp only
  have hh (w : ℂ) := connection_pair hg c hc R hR hm p hp u v w
  have h0 := hh 1
  have h1 := hh Complex.I
  simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    mul_one,mul_zero,add_zero,zero_add] at h0 h1
  have hr : R (c p)≠0 := hpos.ne'
  apply ext_inner_right ℝ
  intro z
  rw [field_span c hc p hp z]
  simp only [inner_add_right,real_inner_smul_right]
  congr 1
  · congr 1
    rw [h0,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      hm p hp 1 1,hm p hp Complex.I 1]
    simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      mul_one,mul_zero,add_zero,zero_add]
    field_simp [hr]
    <;> ring
  · congr 1
    rw [h1,inner_add_left,real_inner_smul_left,real_inner_smul_left,
      hm p hp 1 Complex.I,hm p hp Complex.I Complex.I]
    simp only [Complex.inner,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
      mul_one,mul_zero,add_zero,zero_add]
    field_simp [hr]
    <;> ring
include hg hc hR hm in
/-- The four actual conformal chart connection coefficients, in the coordinate basis. -/
theorem unit_connection (p : M) (hp : p ∈ c.source) (hpos : 0<R (c p)) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    letI := hg
    let E0 := field c 1
    let E1 := field c Complex.I
    let a := fderiv ℝ R (c p) 1/(2*R (c p))
    let b := fderiv ℝ R (c p) Complex.I/(2*R (c p))
    ThinPartConnectionTransport.connection M E0 p (E0 p)=a • E0 p-b • E1 p ∧
    ThinPartConnectionTransport.connection M E1 p (E0 p)=b • E0 p+a • E1 p ∧
    ThinPartConnectionTransport.connection M E0 p (E1 p)=b • E0 p+a • E1 p ∧
    ThinPartConnectionTransport.connection M E1 p (E1 p)=(-a) • E0 p+b • E1 p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := hg
  have h00 := connection_coordinates hg c hc R hR hm p hp hpos 1 1
  have h01 := connection_coordinates hg c hc R hR hm p hp hpos 1 Complex.I
  have h10 := connection_coordinates hg c hc R hR hm p hp hpos Complex.I 1
  have h11 := connection_coordinates hg c hc R hR hm p hp hpos Complex.I Complex.I
  refine ⟨?_,?_,?_,?_⟩
  · simpa [Complex.inner,sub_eq_add_neg,neg_div,neg_smul] using h00
  · simpa [Complex.inner] using h01
  · simpa [Complex.inner] using h10
  · simpa [Complex.inner,neg_div,neg_smul] using h11

include hg hc hR hm in
/-- The actual connection-output field is smooth on the chart source, by its neighborhood formula. -/
theorem connection_regular (hpos : ∀ z∈c.target,0<R z) (p : M) (hp : p ∈ c.source) (u v : ℂ) :
    letI := ThinPartRealModel.chartedSpace M
    letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    letI := hg
    ContMDiffAt P (P).tangent ∞ (fun q => (⟨q,
      ThinPartConnectionTransport.connection M (field c v) q (field c u q)⟩ : TangentBundle P M)) p := by
  letI := ThinPartRealModel.chartedSpace M
  letI : IsManifold P ω M := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  letI := hg
  let A := fun z => (fderiv ℝ R z u*v.re+fderiv ℝ R z v*u.re-
    fderiv ℝ R z 1*inner ℝ u v)/(2*R z)
  let B := fun z => (fderiv ℝ R z u*v.im+fderiv ℝ R z v*u.im-
    fderiv ℝ R z Complex.I*inner ℝ u v)/(2*R z)
  have hD : ContDiffOn ℝ ∞ (fderiv ℝ R) c.target :=
    hR.fderiv_of_isOpen c.open_target (by simp)
  have hd (a : ℂ) : ContDiffOn ℝ ∞ (fun z => fderiv ℝ R z a) c.target :=
    hD.clm_apply contDiffOn_const
  have ha : ContDiffOn ℝ ∞ A c.target :=
    (((hd u).mul contDiffOn_const).add ((hd v).mul contDiffOn_const) |>.sub
      ((hd 1).mul contDiffOn_const)).div (contDiffOn_const.mul hR)
      (fun z hz => mul_ne_zero (by norm_num) (hpos z hz).ne')
  have hb : ContDiffOn ℝ ∞ B c.target :=
    (((hd u).mul contDiffOn_const).add ((hd v).mul contDiffOn_const) |>.sub
      ((hd Complex.I).mul contDiffOn_const)).div (contDiffOn_const.mul hR)
      (fun z hz => mul_ne_zero (by norm_num) (hpos z hz).ne')
  have ha' : ContMDiffAt P IR ∞ (fun q => A (c q)) p :=
    ((ha _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).contMDiffAt.comp p
      ((chart_regular c hc p hp).of_le (by simp))
  have hb' : ContMDiffAt P IR ∞ (fun q => B (c q)) p :=
    ((hb _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).contMDiffAt.comp p
      ((chart_regular c hc p hp).of_le (by simp))
  have h := (ha'.smul_section (field_regular c hc 1 p hp)).add_section
    (hb'.smul_section (field_regular c hc Complex.I p hp))
  apply h.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  apply congrArg (fun t : TangentSpace P q => (⟨q,t⟩ : TangentBundle P M))
  exact connection_coordinates hg c hc R hR hm q hq (hpos (c q) (c.map_source hq)) u v

end Bolza.LocalMaximalityChartKoszul
run_cmd do
  for n in [``Bolza.LocalMaximalityChartKoszul.connection_pair,
      ``Bolza.LocalMaximalityChartKoszul.connection_coordinates,
      ``Bolza.LocalMaximalityChartKoszul.unit_connection,
      ``Bolza.LocalMaximalityChartKoszul.connection_regular] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
