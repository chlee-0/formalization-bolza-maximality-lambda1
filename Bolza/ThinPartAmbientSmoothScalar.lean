/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientResolvent

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientSmoothScalar
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Actual gradient in the global scale-one Fermi metric. -/
def planarGradient (f : Plane → ℝ) (p : Plane) : Plane :=
  (fderiv ℝ f p (1,0),fderiv ℝ f p (0,1)/(Real.cosh p.1)^2)

theorem planarGradient_pair (f : Plane → ℝ) (p v : Plane) :
    ThinPartCollarCylinder.metric 1 p.1 (planarGradient f p) v = fderiv ℝ f p v := by
  rw [ThinPartWeightedDivergence.linear_components (fderiv ℝ f p) v]
  simp only [ThinPartCollarCylinder.metric,planarGradient,one_mul]
  field_simp [ne_of_gt (Real.cosh_pos p.1)]
  <;> ring

theorem planarGradient_smooth (f : Plane → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (planarGradient f) := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (hd.clm_apply contDiff_const).prodMk
    ((hd.clm_apply contDiff_const).div (by fun_prop) (fun p => pow_ne_zero _ (ne_of_gt (Real.cosh_pos p.1))))

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
include h ha

/-- A selected lift defines a tangent; its intrinsic characterization removes the selection below. -/
def smoothGradient (g : Ambient Γ → ℝ) (q : Ambient Γ) : Plane := by
  letI := chartedSpace Γ h
  let p := inverse 1 q.out
  exact mfderiv P P (ThinPartAmbientDivergence.projection Γ) p
    (planarGradient (g ∘ ThinPartAmbientDivergence.projection Γ) p)

theorem projection_surjective : Function.Surjective (ThinPartAmbientDivergence.projection Γ) := by
  intro q
  refine ⟨inverse 1 q.out,?_⟩
  change ambientProjection Γ (lift 1 (inverse 1 q.out)) = q
  rw [inverse_right 1 one_ne_zero]
  exact Quotient.out_eq _

/-- The actual scalar tangent derivative evaluated in the canonical real coordinate. -/
def scalarDifferential (g : Ambient Γ → ℝ) (q : Ambient Γ) (v : Plane) : ℝ := by
  letI := chartedSpace Γ h
  exact (NormedSpace.fromTangentSpace (g q)) (mfderiv P IR g q v)

theorem projection_differential (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR ∞ g → ∀ p v,
      fderiv ℝ (g ∘ ThinPartAmbientDivergence.projection Γ) p v =
        scalarDifferential Γ h g (ThinPartAmbientDivergence.projection Γ p)
          (mfderiv P P (ThinPartAmbientDivergence.projection Γ) p v) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hg p v
  have hh := mfderiv_comp p (hg.mdifferentiable (by simp) _)
    ((ThinPartAmbientDivergence.projection_analytic Γ h ha).mdifferentiable (by simp) p)
  have he := congrArg (fun L => L v) hh
  rw [mfderiv_eq_fderiv] at he
  change fderiv ℝ (g ∘ ThinPartAmbientDivergence.projection Γ) p v =
    scalarDifferential Γ h g (ThinPartAmbientDivergence.projection Γ p)
      (mfderiv P P (ThinPartAmbientDivergence.projection Γ) p v) at he
  exact he

theorem smoothGradient_pair (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR ∞ g → ∀ q v,
      ThinPartAmbientMetric.metricMap Γ h ha q (smoothGradient Γ h g q) v = scalarDifferential Γ h g q v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hg q v
  let p := inverse 1 q.out
  have hp : ThinPartAmbientDivergence.projection Γ p = q := by
    change ambientProjection Γ (lift 1 (inverse 1 q.out)) = q
    rw [inverse_right 1 one_ne_zero]
    exact Quotient.out_eq _
  obtain ⟨u,hu⟩ := (ThinPartAmbientDivergence.projection_tangent_bijective Γ h ha p).2 v
  change ThinPartAmbientMetric.metricMap Γ h ha q
    (mfderiv P P (ThinPartAmbientDivergence.projection Γ) p
      (planarGradient (g ∘ ThinPartAmbientDivergence.projection Γ) p)) v = _
  rw [← hu,← hp,ThinPartAmbientDivergence.projection_metric,planarGradient_pair,
    projection_differential Γ h ha g hg]

theorem smoothGradient_projection (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR ∞ g → ∀ p,
      smoothGradient Γ h g (ThinPartAmbientDivergence.projection Γ p) =
        mfderiv P P (ThinPartAmbientDivergence.projection Γ) p
          (planarGradient (g ∘ ThinPartAmbientDivergence.projection Γ) p) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hg p
  let A : Plane := smoothGradient Γ h g (ThinPartAmbientDivergence.projection Γ p)
  let B : Plane := mfderiv P P (ThinPartAmbientDivergence.projection Γ) p
    (planarGradient (g ∘ ThinPartAmbientDivergence.projection Γ) p)
  have hh (v : Plane) : ThinPartAmbientMetric.metricMap Γ h ha (ThinPartAmbientDivergence.projection Γ p) A v =
      ThinPartAmbientMetric.metricMap Γ h ha (ThinPartAmbientDivergence.projection Γ p) B v := by
    obtain ⟨u,rfl⟩ := (ThinPartAmbientDivergence.projection_tangent_bijective Γ h ha p).2 v
    change ThinPartAmbientMetric.metricMap Γ h ha _ (smoothGradient Γ h g _) _ =
      ThinPartAmbientMetric.metricMap Γ h ha _ (mfderiv P P (ThinPartAmbientDivergence.projection Γ) p _) _
    rw [smoothGradient_pair Γ h ha g hg,ThinPartAmbientDivergence.projection_metric,planarGradient_pair,
      projection_differential Γ h ha g hg]
  have hz : ThinPartAmbientMetric.metricMap Γ h ha (ThinPartAmbientDivergence.projection Γ p) (A-B) (A-B) = 0 := by
    have hs := congrArg (fun L : Plane →L[ℝ] ℝ => L (A-B))
      ((ThinPartAmbientMetric.metricMap Γ h ha (ThinPartAmbientDivergence.projection Γ p)).map_sub A B)
    simp only [IsSubApply.sub_apply] at hs
    exact hs.trans (sub_eq_zero.mpr (hh (A-B)))
  change A = B
  by_contra hn
  exact (ne_of_gt (ThinPartAmbientMetric.metric_positive Γ h ha _ (A-B) (sub_ne_zero.mpr hn))) hz

theorem smoothGradient_regular (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR ∞ g →
      ContMDiff P (P).tangent ∞ (fun q => (⟨q,smoothGradient Γ h g q⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hg q0
  let e := localChart Γ h q0.out
  have he : q0 ∈ e.source := mem_chart_source Plane q0
  have hf : ContDiff ℝ ∞ (g ∘ ThinPartAmbientDivergence.projection Γ) :=
    contMDiff_iff_contDiff.mp (hg.comp ((ThinPartAmbientDivergence.projection_analytic Γ h ha).of_le (by simp)))
  have hp : ContMDiffAt P P ∞ e q0 := (chart_analytic Γ h ha q0.out q0 he).of_le (by simp)
  have hV : ContMDiff P P ∞ (planarGradient (g ∘ ThinPartAmbientDivergence.projection Γ)) :=
    (planarGradient_smooth _ hf).contMDiff
  have hv : ContMDiffAt P P ∞ (fun q => planarGradient (g ∘ ThinPartAmbientDivergence.projection Γ) (e q)) q0 :=
    (hV (e q0)).comp q0 hp
  rw [contMDiffAt_section_iff]
  apply hv.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds he] with q hq
  have heq : ThinPartAmbientDivergence.projection Γ (e q) = q := by
    have hn := localChart_symm Γ h q0.out (e q)
    change e.symm (e q) = ThinPartAmbientDivergence.projection Γ (e q) at hn
    exact hn.symm.trans (e.left_inv hq)
  have hG := smoothGradient_projection Γ h ha g hg (e q)
  rw [heq] at hG
  have hL := ThinPartAmbientMetric.inverse_trivialization Γ h ha q0 q hq
  have hf : ((localChart Γ h q0.out).symm : Plane → Ambient Γ) =
      ThinPartAmbientDivergence.projection Γ := funext (localChart_symm Γ h q0.out)
  rw [hf] at hL
  change smoothGradient Γ h g q =
    mfderiv P P (ThinPartAmbientDivergence.projection Γ) (e q) _ at hG
  rw [← hL] at hG
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem ℝ _ hq,hG]
  exact Trivialization.continuousLinearMapAt_symmL (R := ℝ)
    (trivializationAt Plane (TangentSpace P : Ambient Γ → Type) q0) (show q ∈
      (trivializationAt Plane (TangentSpace P : Ambient Γ → Type) q0).baseSet from hq) _


omit h ha in
/-- Positive-density product rule before descent. -/
theorem weighted_smul (rho f : Plane → ℝ) (hr : ContDiff ℝ 1 rho) (hf : ContDiff ℝ 1 f)
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (p : Plane) (hp : rho p ≠ 0) :
    ThinPartWeightedDivergence.weightedDivergence rho (fun z => f z • V z) p =
      f p*ThinPartWeightedDivergence.weightedDivergence rho V p + fderiv ℝ f p (V p) := by
  have he : (fun z => rho z • (f z • V z)) = (fun z => f z • (rho z • V z)) := by
    funext z
    simp [smul_smul,mul_comm]
  unfold ThinPartWeightedDivergence.weightedDivergence
  rw [he]
  have ht := ThinPartWeightedDivergence.divergence_smul f hf (fun z => rho z • V z) (hr.smul hV) p
  rw [ht]
  simp only [ThinPartWeightedDivergence.directional,map_smul,smul_eq_mul]
  field_simp

/-- The actual intrinsic ambient divergence satisfies the scalar Leibniz rule. -/
theorem divergence_smul (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR ∞ g → ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha, ∀ q,
      ThinPartAmbientDivergence.divergence Γ h (fun y => g y • X.field y) q =
        g q*ThinPartAmbientDivergence.divergence Γ h X.field q + scalarDifferential Γ h g q (X.field q) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hg X q
  obtain ⟨p,rfl⟩ := projection_surjective Γ h ha q
  have hY : ContMDiff P (P).tangent 1
      (fun y => (⟨y,g y • X.field y⟩ : TangentBundle P (Ambient Γ))) :=
    (ThinPartAmbientLocalTests.scalarTest Γ h ha X g hg).regular
  rw [ThinPartAmbientDivergence.divergence_projection Γ h ha _ hY,
    ThinPartAmbientDivergence.divergence_projection Γ h ha _ X.regular]
  have he : ThinPartAmbientDivergence.testField Γ h (fun y => g y • X.field y) =
      fun z => (g ∘ ThinPartAmbientDivergence.projection Γ) z • ThinPartAmbientDivergence.testField Γ h X.field z := by
    funext z
    exact map_smul _ _ _
  rw [he,weighted_smul _ _ (by fun_prop)
    (contMDiff_iff_contDiff.mp (hg.comp ((ThinPartAmbientDivergence.projection_analytic Γ h ha).of_le (by simp))) |>.of_le (by simp))
    _ (ThinPartAmbientDivergence.testField_C1 Γ h ha X.field X.regular) _ (ne_of_gt (Real.cosh_pos _)),
    projection_differential Γ h ha g hg,ThinPartAmbientDivergence.testField_forward Γ h ha X.field p]
  rfl

/-- The constructed gradient has no support outside that of its scalar. -/
theorem smoothGradient_support (g : Ambient Γ → ℝ) :
    Function.support (smoothGradient Γ h g) ⊆ tsupport g := by
  letI := chartedSpace Γ h
  intro q hq
  by_contra hn
  let p := inverse 1 q.out
  have hp : ThinPartAmbientDivergence.projection Γ p = q := by
    change ambientProjection Γ (lift 1 (inverse 1 q.out)) = q
    rw [inverse_right 1 one_ne_zero]
    exact Quotient.out_eq _
  have hc : Tendsto (ThinPartAmbientDivergence.projection Γ) (nhds p) (nhds q) := by
    rw [← hp]
    exact (ThinPartAmbientDivergence.projection_analytic Γ h ha).continuous.continuousAt
  have he : (g ∘ ThinPartAmbientDivergence.projection Γ) =ᶠ[nhds p] 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto hc
  have hd : fderiv ℝ (g ∘ ThinPartAmbientDivergence.projection Γ) p = 0 := by
    rw [he.fderiv_eq]
    change fderiv ℝ (fun _ : Plane => (0 : ℝ)) p = 0
    simp
  apply hq
  change mfderiv P P (ThinPartAmbientDivergence.projection Γ) p (planarGradient _ p) = 0
  simp only [planarGradient,hd,IsZeroApply.zero_apply,zero_div,Prod.mk_zero_zero,map_zero]

/-- A compact smooth scalar supplies a genuine compact tangent test as its gradient. -/
def gradientTest (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR ∞ g)
    (hc : HasCompactSupport g) : ThinPartAmbientWeakTests.TestField Γ h ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  exact ⟨smoothGradient Γ h g,(smoothGradient_regular Γ h ha g hg).of_le (by simp),
    hc.mono' (smoothGradient_support Γ h ha g)⟩

open scoped Bundle in
theorem smoothGradient_energy (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ (hg : ContMDiff P IR ∞ g) (hc : HasCompactSupport g),
      Integrable (fun q => @norm (TangentSpace P q) _ (smoothGradient Γ h g q)^2)
        (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hg hc
  let G := gradientTest Γ h ha g hg hc
  exact (memLp_two_iff_integrable_sq
    (ThinPartAmbientWeakTests.normLoad_continuous Γ h ha G).aestronglyMeasurable).mp
    (ThinPartAmbientWeakTests.normLoad_memLp Γ h ha G)

open scoped Bundle in
theorem smoothGradient_pairing_integrable (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ (hg : ContMDiff P IR ∞ g) (hc : HasCompactSupport g) (X : ThinPartAmbientWeakTests.TestField Γ h ha),
      Integrable (fun q => @inner ℝ (TangentSpace P q) _ (smoothGradient Γ h g q) (X.field q))
        (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartAmbientMetric.analytic_bundle Γ h ha
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  intro hg hc X
  let G := gradientTest Γ h ha g hg hc
  have ht := ContMDiff.inner_bundle (IB := P) (F := Plane) (E := fun q : Ambient Γ => TangentSpace P q)
    (b := id) G.regular X.regular
  have hi := (ThinPartAmbientWeakTests.normLoad_memLp Γ h ha G).integrable_mul
    (ThinPartAmbientWeakTests.normLoad_memLp Γ h ha X)
  exact hi.mono' ht.continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun q => @norm_inner_le_norm ℝ (TangentSpace P q) _ _ _ _ _))

open scoped Bundle in
/-- Actual compact-test Stokes gives the full weak identity for a compact smooth scalar. -/
theorem smooth_weak (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ (hg : ContMDiff P IR ∞ g) (hc : HasCompactSupport g) (X : ThinPartAmbientWeakTests.TestField Γ h ha),
      (∫ q, g q*ThinPartAmbientDivergence.divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) =
        -(∫ q, @inner ℝ (TangentSpace P q) _ (smoothGradient Γ h g q) (X.field q)
          ∂ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hg hc X
  let Y := ThinPartAmbientLocalTests.scalarTest Γ h ha X g hg
  have ht := ThinPartAmbientStokes.divergence_integral Γ h ha Y
  have he (q : Ambient Γ) : ThinPartAmbientDivergence.divergence Γ h Y.field q =
      g q*ThinPartAmbientDivergence.divergence Γ h X.field q +
        @inner ℝ (TangentSpace P q) _ (smoothGradient Γ h g q) (X.field q) := by
    rw [ThinPartAmbientMetric.installed_inner,smoothGradient_pair Γ h ha g hg]
    exact divergence_smul Γ h ha g hg X q
  simp_rw [he] at ht
  have hi := (ThinPartAmbientWeakTests.compact_memLp Γ h ha g hg.continuous hc).integrable_mul
    (ThinPartAmbientWeakTests.divergence_memLp Γ h ha X)
  change Integrable (fun q => g q*ThinPartAmbientDivergence.divergence Γ h X.field q)
    (ThinPartAmbientVolume.metricVolume Γ h) at hi
  rw [integral_add hi (smoothGradient_pairing_integrable Γ h ha g hg hc X)] at ht
  exact eq_neg_of_add_eq_zero_left ht

variable (C : ThinPartAmbientL2.Cover Γ h)

/-- The actual L2 class of a compact smooth scalar. -/
def smoothValue (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR ∞ g)
    (hc : HasCompactSupport g) : ThinPartAmbientWeakGraph.Scalar Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  exact (ThinPartAmbientWeakTests.compact_memLp Γ h ha g hg.continuous hc).toLp g

open scoped Bundle in
def smoothH1 (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR ∞ g)
    (hc : HasCompactSupport g) : ThinPartAmbientScalarH1.ScalarH1 C ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  refine ⟨smoothValue Γ h ha g hg hc,(ThinPartAmbientWeakGraph.valueDomain_iff_manifold C ha _).mpr ?_⟩
  refine ⟨smoothGradient Γ h g,(smoothGradient_regular Γ h ha g hg).continuous.measurable,
    smoothGradient_energy Γ h ha g hg hc,fun X => ?_⟩
  refine ⟨(Lp.memLp (smoothValue Γ h ha g hg hc)).integrable_mul
    (ThinPartAmbientWeakTests.divergence_memLp Γ h ha X),
    smoothGradient_pairing_integrable Γ h ha g hg hc X,?_⟩
  rw [← smooth_weak Γ h ha g hg hc X]
  apply integral_congr_ae
  filter_upwards [(ThinPartAmbientWeakTests.compact_memLp Γ h ha g hg.continuous hc).coeFn_toLp] with q hq
  rw [show smoothValue Γ h ha g hg hc q = g q from hq]

theorem smoothH1_value (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR ∞ g)
    (hc : HasCompactSupport g) :
    ThinPartAmbientScalarH1.value C ha (smoothH1 Γ h ha C g hg hc) = smoothValue Γ h ha g hg hc := rfl

open scoped Bundle in
theorem smoothH1_gradient (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR ∞ g)
    (hc : HasCompactSupport g) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
      ThinPartAmbientScalarH1.gradient C ha (smoothH1 Γ h ha C g hg hc) q = smoothGradient Γ h g q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  apply ThinPartAmbientScalarH1.field_unique C ha _ _
    (smoothGradient_regular Γ h ha g hg).continuous.measurable (smoothGradient_energy Γ h ha g hg hc)
  intro X
  rw [smoothH1_value,← smooth_weak Γ h ha g hg hc X]
  apply integral_congr_ae
  filter_upwards [(ThinPartAmbientWeakTests.compact_memLp Γ h ha g hg.continuous hc).coeFn_toLp] with q hq
  rw [show smoothValue Γ h ha g hg hc q = g q from hq]

/-- The actual H1 values separate every actual L2 scalar by the manifold fundamental lemma. -/
theorem value_annihilator (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hf : ∀ u : ThinPartAmbientScalarH1.ScalarH1 C ha,
      inner ℝ (ThinPartAmbientScalarH1.value C ha u) f = 0) : f = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  letI := ThinPartAmbientLocalTests.ambient_sigmaCompact Γ h
  letI := ThinPartAmbientVolume.metricVolume_locallyFinite Γ h ha
  have hz : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, f q = 0 := by
    apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero P ((Lp.memLp f).locallyIntegrable (by norm_num))
    intro g hg hc
    have he := hf (smoothH1 Γ h ha C g hg hc)
    rw [smoothH1_value,smoothValue,ThinPartAmbientWeakGraph.scalar_pair] at he
    exact he
  apply Lp.ext
  filter_upwards [hz,Lp.coeFn_zero ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h)] with q hq h0
  simp only [hq,h0,Pi.zero_apply]

/-- Density is derived from actual smooth scalar admission; the H1 norm remains its graph norm. -/
theorem inclusion_denseRange :
    letI := ThinPartAmbientScalarH1.scalarNormedGroup C ha
    letI := ThinPartAmbientScalarH1.scalarInnerProduct C ha
    DenseRange (ThinPartAmbientResolvent.inclusion C ha) := by
  letI := ThinPartAmbientScalarH1.scalarNormedGroup C ha
  letI := ThinPartAmbientScalarH1.scalarInnerProduct C ha
  change Dense ((ThinPartAmbientResolvent.inclusion C ha).range : Set (ThinPartAmbientWeakGraph.Scalar Γ h))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  have hz : f = 0 := value_annihilator Γ h ha C f (fun u => by
    have he := hf _ (show ThinPartAmbientResolvent.inclusion C ha u ∈
      (ThinPartAmbientResolvent.inclusion C ha).range from ⟨u,rfl⟩)
    simpa only [ThinPartAmbientResolvent.inclusion_apply] using he)
  exact hz

local instance : NormedAddCommGroup (ThinPartAmbientScalarH1.ScalarH1 C ha) :=
  ThinPartAmbientScalarH1.scalarNormedGroup C ha
local instance : InnerProductSpace ℝ (ThinPartAmbientScalarH1.ScalarH1 C ha) :=
  ThinPartAmbientScalarH1.scalarInnerProduct C ha
local instance : CompleteSpace (ThinPartAmbientScalarH1.ScalarH1 C ha) :=
  ThinPartAmbientScalarH1.scalar_complete C ha

/-- Density removes the possible annihilator kernel of the actual shifted weak solution. -/
theorem solve_eq_zero (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hf : ThinPartAmbientResolvent.solve C ha f = 0) : f = 0 := by
  apply value_annihilator Γ h ha C f
  intro u
  have he := (ThinPartAmbientResolvent.inclusion C ha).adjoint_inner_right u f
  change inner ℝ u (ThinPartAmbientResolvent.solve C ha f) = _ at he
  rw [hf,inner_zero_right,ThinPartAmbientResolvent.inclusion_apply] at he
  exact he.symm

theorem solve_injective : Function.Injective (ThinPartAmbientResolvent.solve C ha) := by
  intro f g hfg
  apply sub_eq_zero.mp
  apply solve_eq_zero Γ h ha C
  rw [map_sub,hfg,sub_self]

theorem resolvent_eq_zero (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (hf : ThinPartAmbientResolvent.resolvent C ha f = 0) : f = 0 := by
  apply solve_eq_zero Γ h ha C
  apply norm_eq_zero.mp
  have he := ThinPartAmbientResolvent.resolvent_positive C ha f
  rw [hf,inner_zero_left] at he
  exact sq_eq_zero_iff.mp he.symm

theorem resolvent_injective : Function.Injective (ThinPartAmbientResolvent.resolvent C ha) := by
  intro f g hfg
  apply sub_eq_zero.mp
  apply resolvent_eq_zero Γ h ha C
  rw [map_sub,hfg,sub_self]

theorem resolvent_strict_positive (f : ThinPartAmbientWeakGraph.Scalar Γ h) (hf : f ≠ 0) :
    0 < inner ℝ (ThinPartAmbientResolvent.resolvent C ha f) f := by
  rw [ThinPartAmbientResolvent.resolvent_positive]
  apply sq_pos_of_pos
  exact norm_pos_iff.mpr (fun hz => hf (solve_eq_zero Γ h ha C f hz))

/-- The actual positive symmetric L2 weak resolvent has dense range. -/
theorem resolvent_denseRange : DenseRange (ThinPartAmbientResolvent.resolvent C ha) := by
  change Dense ((ThinPartAmbientResolvent.resolvent C ha).range : Set (ThinPartAmbientWeakGraph.Scalar Γ h))
  apply Submodule.dense_iff_topologicalClosure_eq_top.mpr
  apply Submodule.topologicalClosure_eq_top_iff.mpr
  apply (Submodule.eq_bot_iff _).mpr
  intro f hf
  have he := hf _ (show ThinPartAmbientResolvent.resolvent C ha f ∈
    (ThinPartAmbientResolvent.resolvent C ha).range from ⟨f,rfl⟩)
  have hz : f = 0 := by
    by_contra hn
    exact ne_of_gt (resolvent_strict_positive Γ h ha C f hn) he
  exact hz

omit h ha in
/-- The genuine cyclic quotient realizes both density assertions, without finite total volume. -/
theorem genuine_cyclic_density :
    let D := ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1)
    DenseRange (ThinPartAmbientResolvent.inclusion D (cyclic_analytic 1)) ∧
      DenseRange (ThinPartAmbientResolvent.resolvent D (cyclic_analytic 1)) := by
  exact ⟨inclusion_denseRange _ _ _ _,resolvent_denseRange _ _ _ _⟩

end Bolza.ThinPartAmbientSmoothScalar
