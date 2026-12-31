/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPDiskRealHarmonicPullback
public import Mathlib.Analysis.Complex.Conformal
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
namespace Bolza.WPDiskRealHolomorphy
open Complex Metric Set Topology Filter Bundle
open scoped ContDiff Manifold ComplexConjugate UpperHalfPlane
open WPDiskRealHarmonicPullback
theorem local_branch (a b : ℂ → ℂ) (x : ℂ)
    (ha : ContinuousAt a x) (hb : ContinuousAt b x)
    (hn : a x ≠ 0 ∨ b x ≠ 0)
    (hp : ∀ᶠ u in 𝓝 x, a u * conj (b u)=0) :
    (∀ᶠ u in 𝓝 x,b u=0) ∨ (∀ᶠ u in 𝓝 x,a u=0) := by
  rcases hn with hn|hn
  · left
    filter_upwards [ha.eventually_ne hn,hp] with u hu hprod
    have h := (mul_eq_zero.mp hprod).resolve_left hu
    simpa only [map_eq_zero] using h
  · right
    filter_upwards [hb.eventually_ne hn,hp] with u hu hprod
    have hn' : conj (b u) ≠ 0 := by
      intro he
      apply hu
      have hh := congrArg (conj : ℂ → ℂ) he
      simpa only [Complex.conj_conj,map_zero] using hh
    exact (mul_eq_zero.mp hprod).resolve_right hn'

theorem positive_quadratic (f q : ℂ → ℂ) (x : ℂ)
    (hf : ∀ᶠ u in 𝓝 x,DifferentiableAt ℝ f u ∧
      fderiv ℝ f u I=I*fderiv ℝ f u 1)
    (hq : AnalyticAt ℂ q (f x)) :
    DifferentiableAt ℂ (fun u => q (f u)*(fderiv ℝ f u 1)^2) x := by
  have hd : ∀ᶠ u in 𝓝 x,DifferentiableAt ℂ f u := by
    filter_upwards [hf] with u hu
    exact differentiableAt_complex_iff_differentiableAt_real.mpr ⟨hu.1,by simpa only [smul_eq_mul] using hu.2⟩
  have hfa : AnalyticAt ℂ f x := Complex.analyticAt_iff_eventually_differentiableAt.mpr hd
  have hmain := ((hq.comp hfa).mul (hfa.deriv.pow 2)).differentiableAt
  apply hmain.congr_of_eventuallyEq
  filter_upwards [hf] with u hu
  change q (f u)*(fderiv ℝ f u 1)^2=q (f u)*(deriv f u)^2
  rw [complexOfReal_deriv hu.1 (by simpa only [smul_eq_mul] using hu.2)]

theorem negative_quadratic (f q : ℂ → ℂ) (x : ℂ)
    (hf : ∀ᶠ u in 𝓝 x,DifferentiableAt ℝ f u ∧
      fderiv ℝ f u I= -I*fderiv ℝ f u 1)
    (hq : AnalyticAt ℂ q (f x)) :
    DifferentiableAt ℂ (fun u => conj (q (f u)*(fderiv ℝ f u 1)^2)) x := by
  let g : ℂ → ℂ := f ∘ conj
  have hnear : ∀ᶠ v in 𝓝 (conj x),DifferentiableAt ℝ f (conj v) ∧
      fderiv ℝ f (conj v) I= -I*fderiv ℝ f (conj v) 1 := by
    have hcont : ContinuousAt (conj : ℂ → ℂ) (conj x) := Complex.continuous_conj.continuousAt
    have hf' : ∀ᶠ u in 𝓝 (conj (conj x)),DifferentiableAt ℝ f u ∧
        fderiv ℝ f u I= -I*fderiv ℝ f u 1 := by
      simpa only [Complex.conj_conj] using hf
    exact hcont.eventually hf'
  have hgdiff (v : ℂ) (hv : DifferentiableAt ℝ f (conj v)) :
      DifferentiableAt ℝ g v := hv.comp v Complex.conjCLE.differentiableAt
  have hgder (v : ℂ) (hv : DifferentiableAt ℝ f (conj v)) (w : ℂ) :
      fderiv ℝ g v w=fderiv ℝ f (conj v) (conj w) := by
    rw [show g=f ∘ conj from rfl,fderiv_comp v hv Complex.conjCLE.differentiableAt]
    rw [show fderiv ℝ (conj : ℂ → ℂ) v=Complex.conjCLE.toContinuousLinearMap from Complex.conjCLE.fderiv]
    rfl
  have hgp : ∀ᶠ v in 𝓝 (conj x),DifferentiableAt ℝ g v ∧
      fderiv ℝ g v I=I*fderiv ℝ g v 1 := by
    filter_upwards [hnear] with v hv
    refine ⟨hgdiff v hv.1,?_⟩
    rw [hgder v hv.1 I,hgder v hv.1 1,Complex.conj_I,map_one (starRingEnd ℂ),map_neg,hv.2]
    ring
  have hqg : AnalyticAt ℂ q (g (conj x)) := by simpa only [g,Function.comp_apply,Complex.conj_conj] using hq
  have hhol := (positive_quadratic g q (conj x) hgp hqg).conj_conj
  simp only [Complex.conj_conj] at hhol
  apply hhol.congr_of_eventuallyEq
  filter_upwards [hf] with u hu
  have hv : DifferentiableAt ℝ f (conj (conj u)) := by simpa only [Complex.conj_conj] using hu.1
  change conj (q (f u)*(fderiv ℝ f u 1)^2)=
    conj (q (g (conj u))*(fderiv ℝ g (conj u) 1)^2)
  rw [hgder (conj u) hv 1,map_one (starRingEnd ℂ)]
  simp only [g,Function.comp_apply,Complex.conj_conj]


theorem recover_holomorphic_at (f q : ℂ → ℂ) (x : ℂ)
    (hf : ContDiffAt ℝ 1 f x) (hq : AnalyticAt ℂ q (f x))
    (hc : ∀ᶠ u in 𝓝 x, ‖fderiv ℝ f u 1‖^2=‖fderiv ℝ f u I‖^2 ∧
      (fderiv ℝ f u 1).re*(fderiv ℝ f u I).re+
        (fderiv ℝ f u 1).im*(fderiv ℝ f u I).im=0 ∧ fderiv ℝ f u 1 ≠ 0) :
    DifferentiableAt ℂ (fun u => recover (q (f u)) (fderiv ℝ f u 1) (fderiv ℝ f u I)) x := by
  let A := fun u => fderiv ℝ f u (1:ℂ)
  let B := fun u => fderiv ℝ f u I
  let a := fun u => alpha (A u) (B u)
  let b := fun u => beta (A u) (B u)
  have hfc : ContinuousAt (fderiv ℝ f) x := hf.continuousAt_fderiv (by norm_num)
  have hA : ContinuousAt A x := hfc.clm_apply continuousAt_const
  have hB : ContinuousAt B x := hfc.clm_apply continuousAt_const
  have ha : ContinuousAt a x := (hA.sub (continuousAt_const.mul hB)).div_const 2
  have hb : ContinuousAt b x := (hA.add (continuousAt_const.mul hB)).div_const 2
  have hn : a x ≠ 0 ∨ b x ≠ 0 := by
    by_cases ha0 : a x=0
    · right
      intro hb0
      have he := alpha_beta (A x) (B x)
      change a x+b x=A x at he
      rw [ha0,hb0,zero_add] at he
      exact hc.self_of_nhds.2.2 he.symm
    · exact Or.inl ha0
  have hp : ∀ᶠ u in 𝓝 x,a u*conj (b u)=0 := by
    filter_upwards [hc] with u hu
    exact wirtinger_product (A u) (B u) hu.1 hu.2.1
  have hfd : ∀ᶠ u in 𝓝 x,DifferentiableAt ℝ f u := by
    filter_upwards [hf.eventually (by norm_num)] with u hu
    exact hu.differentiableAt (by simp)
  rcases local_branch a b x ha hb hn hp with hpos|hneg
  · have hs : ∀ᶠ u in 𝓝 x,DifferentiableAt ℝ f u ∧
        fderiv ℝ f u I=I*fderiv ℝ f u 1 := by
      filter_upwards [hfd,hpos] with u hu hbu
      exact ⟨hu,(beta_zero (A u) (B u)).mp hbu⟩
    apply (positive_quadratic f q x hs hq).congr_of_eventuallyEq
    filter_upwards [hpos] with u hu
    change recover (q (f u)) (A u) (B u)=q (f u)*(A u)^2
    rw [(beta_zero (A u) (B u)).mp hu,recover_positive]
  · have hs : ∀ᶠ u in 𝓝 x,DifferentiableAt ℝ f u ∧
        fderiv ℝ f u I= -I*fderiv ℝ f u 1 := by
      filter_upwards [hfd,hneg] with u hu hau
      exact ⟨hu,(alpha_zero (A u) (B u)).mp hau⟩
    apply (negative_quadratic f q x hs hq).congr_of_eventuallyEq
    filter_upwards [hneg] with u hu
    change recover (q (f u)) (A u) (B u)=conj (q (f u)*(A u)^2)
    rw [(alpha_zero (A u) (B u)).mp hu,recover_negative]


open GluedCurve CurveAtlas H0RealHolomorphic
open Bolza.ThinPartCayleySchwarz
local notation "Ir" => 𝓘(ℝ,ℂ)
attribute [local instance] H0RealTensorBundle.canonicalCotAdd

/-- A genuine original chart germ for the coefficient from BOTH real tangent inputs. -/
theorem realPull_chart_germ (H : RealHolomorphicSection) (f : ℂ → Space) (u : ℂ)
    (hf : ∀ᶠ v in 𝓝 u, MDifferentiableAt Ir Ir f v)
    (hc : ContinuousAt f u) (i : Bool) (k : Kind) (hp : f u∈(chart i k).source) :
    realPullCoefficient H.val f =ᶠ[𝓝 u] (fun v =>
      recover (parameterCoefficientR H.val i k ((chart i k) (f v)))
        (fderiv ℝ ((chart i k) ∘ f) v 1) (fderiv ℝ ((chart i k) ∘ f) v I)) := by
  filter_upwards [hf,hc.preimage_mem_nhds ((chart i k).open_source.mem_nhds hp)] with v hv hvp
  rw [realPull_in_chart H.val H.property.1 H.property.2.1 f v i k hvp,
    chartDerivative_fderiv f v hv i k hvp 1,chartDerivative_fderiv f v hv i k hvp I]
  simp only [parameterCoefficientR,(chart i k).left_inv hvp]

/-- Positive actual metric columns imply holomorphy locally in either orientation. -/
theorem realPull_holomorphic (C : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p,0<rho i k p)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (H : RealHolomorphicSection) (f : ℂ → Space) (D : Set ℂ) (hD : IsOpen D)
    (hf : ContMDiffOn Ir Ir 1 f D) (d : ℂ → ℝ) (hd : ∀ u∈D,0<d u)
    (hm : ∀ u∈D,∀ v w : ℂ,g0.g.inner (f u) (mfderiv Ir Ir f u v) (mfderiv Ir Ir f u w)=
      d u*(v.re*w.re+v.im*w.im)) :
    DifferentiableOn ℂ (realPullCoefficient H.val f) D := by
  intro u hu
  have hfu := hf.contMDiffAt (hD.mem_nhds hu)
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover (f u)
  have ht : ContMDiffAt Ir Ir 1 (chart i k) (f u) :=
    (contMDiffOn_of_mem_maximalAtlas (I := Ir) (n := 1)
      (StructureGroupoid.subset_maximalAtlas _ (chart_mem i k))).contMDiffAt
      ((chart i k).open_source.mem_nhds hp)
  have hcomp : ContDiffAt ℝ 1 ((chart i k) ∘ f) u := (ht.comp u hfu).contDiffAt
  have hpq := (chart i k).map_source hp
  rw [CurveAtlas.chart_target i k] at hpq
  have hq : AnalyticAt ℂ (parameterCoefficientR H.val i k) ((chart i k) (f u)) :=
    (H.property.2.2 i k).analyticAt ((parameters k).isOpen.mem_nhds hpq)
  have hfd : ∀ᶠ v in 𝓝 u,MDifferentiableAt Ir Ir f v := by
    filter_upwards [hD.mem_nhds hu] with v hv
    exact (hf.contMDiffAt (hD.mem_nhds hv)).mdifferentiableAt (by simp)
  have hcols : ∀ᶠ v in 𝓝 u,
      ‖fderiv ℝ ((chart i k) ∘ f) v 1‖^2=‖fderiv ℝ ((chart i k) ∘ f) v I‖^2 ∧
      (fderiv ℝ ((chart i k) ∘ f) v 1).re*(fderiv ℝ ((chart i k) ∘ f) v I).re+
        (fderiv ℝ ((chart i k) ∘ f) v 1).im*(fderiv ℝ ((chart i k) ∘ f) v I).im=0 ∧
      fderiv ℝ ((chart i k) ∘ f) v 1 ≠ 0 := by
    filter_upwards [hD.mem_nhds hu,hfd,hfu.continuousAt.preimage_mem_nhds
      ((chart i k).open_source.mem_nhds hp)] with v hv hvf hvp
    have hh := columns_of_metric (rho i k ⟨f v,hvp⟩) (d v)
      (chartDerivative f v i k hvp) (hpos i k _) (hd v hv)
      (actual_chart_metric C rho hr g0 hbase f v i k hvp (d v) (hm v hv))
    simpa only [chartDerivative_fderiv f v hvf i k hvp 1,
      chartDerivative_fderiv f v hvf i k hvp I] using hh.2
  exact ((recover_holomorphic_at ((chart i k) ∘ f) (parameterCoefficientR H.val i k) u
    hcomp hq hcols).congr_of_eventuallyEq
      (realPull_chart_germ H f u hfd hfu.continuousAt i k hp)).differentiableWithinAt

/-- The native cover requires REAL C1 regularity, with the actual full tangent metric law. -/
theorem disk_holomorphic (C : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hpos : ∀ i k p,0<rho i k p)
    (g0 : RiemannianBundle (fun p : Space => TangentSpace Ir p))
    (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
    (pr : ℍ → Space) (hpr : ContMDiff Ir Ir 1 pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr z)
      (mfderiv Ir Ir pr z v) (mfderiv Ir Ir pr z w)=
      ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
    (H : RealHolomorphicSection) (z : ℍ) :
    DifferentiableOn ℂ (diskRecovered H.val pr z) (ball 0 1) := by
  apply realPull_holomorphic C rho hr hpos g0 hbase H (pr ∘ fromDisk z) _ isOpen_ball (d := WPDiskMeanValue.density)
  · intro u hu
    exact ((hpr.contMDiffAt.comp u
      ((WPDiskVolume.fromDisk_real_analyticAt z u (by simpa only [mem_ball,dist_zero_right] using hu)).of_le
        (by simp))).contMDiffWithinAt)
  · intro u hu
    exact disk_density_positive u (by simpa only [mem_ball,dist_zero_right] using hu)
  · intro u hu v w
    exact disk_real_metric g0 pr (hpr.mdifferentiable (by simp)) hg z u v w
      (by simpa only [mem_ball,dist_zero_right] using hu)
end Bolza.WPDiskRealHolomorphy

run_cmd do
  for n in [
      ``Bolza.WPDiskRealHolomorphy.local_branch,
      ``Bolza.WPDiskRealHolomorphy.positive_quadratic,
      ``Bolza.WPDiskRealHolomorphy.negative_quadratic,
      ``Bolza.WPDiskRealHolomorphy.recover_holomorphic_at,
      ``Bolza.WPDiskRealHolomorphy.realPull_chart_germ,
      ``Bolza.WPDiskRealHolomorphy.realPull_holomorphic,
      ``Bolza.WPDiskRealHolomorphy.disk_holomorphic] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in value"

#print Bolza.WPDiskRealHolomorphy.local_branch
#print axioms Bolza.WPDiskRealHolomorphy.local_branch
#print Bolza.WPDiskRealHolomorphy.positive_quadratic
#print axioms Bolza.WPDiskRealHolomorphy.positive_quadratic
#print Bolza.WPDiskRealHolomorphy.negative_quadratic
#print axioms Bolza.WPDiskRealHolomorphy.negative_quadratic
#print Bolza.WPDiskRealHolomorphy.recover_holomorphic_at
#print axioms Bolza.WPDiskRealHolomorphy.recover_holomorphic_at
#print Bolza.WPDiskRealHolomorphy.realPull_chart_germ
#print axioms Bolza.WPDiskRealHolomorphy.realPull_chart_germ
#print Bolza.WPDiskRealHolomorphy.realPull_holomorphic
#print axioms Bolza.WPDiskRealHolomorphy.realPull_holomorphic
#print Bolza.WPDiskRealHolomorphy.disk_holomorphic
#print axioms Bolza.WPDiskRealHolomorphy.disk_holomorphic
