/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.Reference
import Bolza.ThinPartAmbientSmoothScalar

/-! H¹ admission for a continuously differentiable trial on the actual
reference surface, using its native weak gradient and compact Stokes. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.KYBall.OctagonTrialC1Admission

open Topology MeasureTheory Set Filter Bundle GluedCurve WPNativeBolzaEvaluation
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartAmbientSmoothScalar (planarGradient planarGradient_pair smoothGradient
  scalarDifferential projection_surjective weighted_smul)

attribute [local instance] T3AxialBaseline.sourcePseudoMetric
  T3AxialBaseline.sourceCharts T3AxialBaseline.sourceManifold

local notation "P" => 𝓘(ℝ, Plane)
local notation "IR" => 𝓘(ℝ, ℝ)

private theorem planarGradient_continuous (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) :
    Continuous (planarGradient f) := by
  have hd := hf.continuous_fderiv (by simp)
  exact (hd.clm_apply continuous_const).prodMk
    ((hd.clm_apply continuous_const).div (by fun_prop)
      (fun p => pow_ne_zero _ (Real.cosh_pos p.1).ne'))

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
include h ha

private theorem projection_differential (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR 1 g → ∀ p v,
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

private theorem gradient_pair (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR 1 g → ∀ q v,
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

private theorem gradient_projection (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR 1 g → ∀ p,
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
    rw [gradient_pair Γ h ha g hg,ThinPartAmbientDivergence.projection_metric,planarGradient_pair,
      projection_differential Γ h ha g hg]
  have hz : ThinPartAmbientMetric.metricMap Γ h ha (ThinPartAmbientDivergence.projection Γ p) (A-B) (A-B) = 0 := by
    have hs := congrArg (fun L : Plane →L[ℝ] ℝ => L (A-B))
      ((ThinPartAmbientMetric.metricMap Γ h ha (ThinPartAmbientDivergence.projection Γ p)).map_sub A B)
    simp only [IsSubApply.sub_apply] at hs
    exact hs.trans (sub_eq_zero.mpr (hh (A-B)))
  change A = B
  by_contra hn
  exact (ne_of_gt (ThinPartAmbientMetric.metric_positive Γ h ha _ (A-B) (sub_ne_zero.mpr hn))) hz

private theorem gradient_regular (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR 1 g →
      ContMDiff P (P).tangent 0 (fun q => (⟨q,smoothGradient Γ h g q⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hg q0
  let e := localChart Γ h q0.out
  have he : q0 ∈ e.source := mem_chart_source Plane q0
  have hf : ContDiff ℝ 1 (g ∘ ThinPartAmbientDivergence.projection Γ) :=
    contMDiff_iff_contDiff.mp (hg.comp ((ThinPartAmbientDivergence.projection_analytic Γ h ha).of_le (by simp)))
  have hp : ContMDiffAt P P 0 e q0 := (chart_analytic Γ h ha q0.out q0 he).of_le (by simp)
  have hV : ContMDiff P P 0 (planarGradient (g ∘ ThinPartAmbientDivergence.projection Γ)) :=
    ((contDiff_zero.mpr (planarGradient_continuous _ hf)).contMDiff)
  have hv : ContMDiffAt P P 0 (fun q => planarGradient (g ∘ ThinPartAmbientDivergence.projection Γ) (e q)) q0 :=
    (hV (e q0)).comp q0 hp
  rw [contMDiffAt_section_iff]
  apply hv.congr_of_eventuallyEq
  filter_upwards [e.open_source.mem_nhds he] with q hq
  have heq : ThinPartAmbientDivergence.projection Γ (e q) = q := by
    have hn := localChart_symm Γ h q0.out (e q)
    change e.symm (e q) = ThinPartAmbientDivergence.projection Γ (e q) at hn
    exact hn.symm.trans (e.left_inv hq)
  have hG := gradient_projection Γ h ha g hg (e q)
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


private theorem divergence_smul (g : Ambient Γ → ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P IR 1 g → ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha, ∀ q,
      ThinPartAmbientDivergence.divergence Γ h (fun y => g y • X.field y) q =
        g q*ThinPartAmbientDivergence.divergence Γ h X.field q + scalarDifferential Γ h g q (X.field q) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hg X q
  obtain ⟨p,rfl⟩ := projection_surjective Γ h ha q
  have hY : ContMDiff P (P).tangent 1
      (fun y => (⟨y, g y • X.field y⟩ : TangentBundle P (Ambient Γ))) :=
    hg.smul_section X.regular
  rw [ThinPartAmbientDivergence.divergence_projection Γ h ha _ hY,
    ThinPartAmbientDivergence.divergence_projection Γ h ha _ X.regular]
  have he : ThinPartAmbientDivergence.testField Γ h (fun y => g y • X.field y) =
      fun z => (g ∘ ThinPartAmbientDivergence.projection Γ) z • ThinPartAmbientDivergence.testField Γ h X.field z := by
    funext z
    exact map_smul _ _ _
  rw [he,weighted_smul _ _ (by fun_prop)
    (contMDiff_iff_contDiff.mp (hg.comp ((ThinPartAmbientDivergence.projection_analytic Γ h ha).of_le (by simp))))
    _ (ThinPartAmbientDivergence.testField_C1 Γ h ha X.field X.regular) _ (ne_of_gt (Real.cosh_pos _)),
    projection_differential Γ h ha g hg,ThinPartAmbientDivergence.testField_forward Γ h ha X.field p]
  rfl


variable (A : ThinPartAmbientL2.Cover Γ h)

local notation "ν" => ThinPartAmbientVolume.metricVolume Γ h

set_option maxHeartbeats 4000000 in
/-- The native weak gradient of a C¹ scalar on the compact quotient. -/
private def ambientH1WithGradient [CompactSpace (Ambient Γ)] (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR 1 g) :
    {u : ThinPartAmbientScalarH1.ScalarH1 A ha //
      ∀ᵐ q ∂ν, ThinPartAmbientScalarH1.gradient A ha u q = smoothGradient Γ h g q} := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartAmbientMetric.analytic_bundle Γ h ha
  letI : IsContMDiffRiemannianBundle P 0 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  letI := ThinPartAmbientVolume.metricVolume_locallyFinite Γ h ha
  let V := smoothGradient Γ h g
  have hV := gradient_regular Γ h ha g hg
  have hgLp := ThinPartAmbientWeakTests.compact_memLp Γ h ha g hg.continuous
    (HasCompactSupport.of_compactSpace g)
  have hE : Integrable (fun q => @norm (TangentSpace P q) _ (V q)^2) ν := by
    have h := ContMDiff.inner_bundle (IB := P) (F := Plane)
      (E := fun q : Ambient Γ => TangentSpace P q) (b := id) hV hV
    simpa only [real_inner_self_eq_norm_sq] using
      h.continuous.integrable_of_hasCompactSupport (μ := ν) (HasCompactSupport.of_compactSpace _)
  have hw (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
      Integrable (fun q => hgLp.toLp g q * ThinPartAmbientDivergence.divergence Γ h X.field q) ν ∧
      Integrable (fun q => @inner ℝ (TangentSpace P q) _ (V q) (X.field q)) ν ∧
      (∫ q, hgLp.toLp g q * ThinPartAmbientDivergence.divergence Γ h X.field q ∂ν) =
        -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (X.field q) ∂ν) := by
    have hX := X.regular.of_le (show (0 : WithTop ℕ∞) ≤ 1 by simp)
    have hPair := ContMDiff.inner_bundle (IB := P) (F := Plane)
      (E := fun q : Ambient Γ => TangentSpace P q) (b := id) hV hX
    have hRight : Integrable (fun q => @inner ℝ (TangentSpace P q) _ (V q) (X.field q)) ν :=
      hPair.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hDiv := ThinPartAmbientWeakTests.divergence_memLp Γ h ha X
    have hLeft : Integrable (fun q => g q * ThinPartAmbientDivergence.divergence Γ h X.field q) ν :=
      hgLp.integrable_mul hDiv
    refine ⟨(Lp.memLp (hgLp.toLp g)).integrable_mul hDiv, hRight, ?_⟩
    let Y : ThinPartAmbientWeakTests.TestField Γ h ha :=
      ⟨fun q => g q • X.field q, hg.smul_section X.regular, HasCompactSupport.of_compactSpace _⟩
    have ht := ThinPartAmbientStokes.divergence_integral Γ h ha Y
    have he (q : Ambient Γ) : ThinPartAmbientDivergence.divergence Γ h Y.field q =
        g q * ThinPartAmbientDivergence.divergence Γ h X.field q +
          @inner ℝ (TangentSpace P q) _ (V q) (X.field q) := by
      rw [ThinPartAmbientMetric.installed_inner, gradient_pair Γ h ha g hg]
      exact divergence_smul Γ h ha g hg X q
    simp_rw [he] at ht
    rw [integral_add hLeft hRight] at ht
    calc
      _ = ∫ q, g q * ThinPartAmbientDivergence.divergence Γ h X.field q ∂ν := by
        apply integral_congr_ae
        filter_upwards [hgLp.coeFn_toLp] with q hq
        rw [hq]
      _ = _ := eq_neg_of_add_eq_zero_left ht

  let u : ThinPartAmbientScalarH1.ScalarH1 A ha :=
    ⟨hgLp.toLp g, (ThinPartAmbientWeakGraph.valueDomain_iff_manifold A ha _).mpr
      ⟨V, hV.continuous.measurable, hE, hw⟩⟩
  refine ⟨u, ?_⟩
  exact ThinPartAmbientScalarH1.field_unique A ha u V hV.continuous.measurable hE
    (fun X => (hw X).2.2)

private def ambientH1 [CompactSpace (Ambient Γ)] (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR 1 g) :
    ThinPartAmbientScalarH1.ScalarH1 A ha :=
  (ambientH1WithGradient Γ h ha A g hg).val

set_option maxHeartbeats 2000000 in
private theorem ambientH1_value [CompactSpace (Ambient Γ)] (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P IR 1 g) :
    ∀ᵐ q ∂ν, ThinPartAmbientScalarH1.value A ha (ambientH1 Γ h ha A g hg) q = g q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have hgLp := ThinPartAmbientWeakTests.compact_memLp Γ h ha g hg.continuous
    (HasCompactSupport.of_compactSpace g)
  change (fun q => hgLp.toLp g q) =ᵐ[ν] g
  exact hgLp.coeFn_toLp

section Source

variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
  [MeasurableSpace M] [BorelSpace M] [RiemannianBundle (fun y : M => TangentSpace P y)]
  [CompactSpace M]
variable (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
  (ep : ∀ z, e (ambientProjection Γ z) = pr z) (sm : IsLocalDiffeomorph 𝓘(ℝ,ℂ) P ω pr)
  (hg : ∀ (z : ℍ) (u v : TangentSpace 𝓘(ℝ,ℂ) z),
    inner ℝ (mfderiv 𝓘(ℝ,ℂ) P pr z u) (mfderiv 𝓘(ℝ,ℂ) P pr z v) =
      upperMetric z (ThinPartFermiCovering.realTangent z u) (ThinPartFermiCovering.realTangent z v))

omit ha in
set_option maxHeartbeats 2000000 in
theorem c1_admission_with_gradient (g : M → ℝ) (hs : ContMDiff P IR 1 g) :
    ∃ u : ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A,
      (∀ᵐ y ∂ThinPartSourceVolume.metricVolume Γ h e,
        ThinPartSourceH1.value Γ h pr e ep sm hg A u y = g y) ∧
      (∀ᵐ y ∂ThinPartSourceVolume.metricVolume Γ h e,
        ThinPartSourceH1.gradient Γ h pr e ep sm hg A u y =
          ThinPartSourceTests.pushforward Γ h e (smoothGradient Γ h (g ∘ e)) y) := by
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI : CompactSpace (Ambient Γ) := e.symm.compactSpace
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have hf : ContMDiff P IR 1 (g ∘ e) :=
    hs.comp ((ThinPartSmoothSource.forward_analytic Γ h pr e ep sm).of_le (by simp))
  let v := ambientH1 Γ h ha A (g ∘ e) hf
  let u := (ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A).symm v
  refine ⟨u, ?_, ?_⟩
  · have hv := ambientH1_value Γ h ha A (g ∘ e) hf
    have hi := (ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae hv
    filter_upwards [ThinPartSourceVolume.scalarPush_ae Γ h pr e ep sm hg
      (ThinPartAmbientScalarH1.value A ha v), hi] with y hy hval
    change ThinPartSourceH1.value Γ h pr e ep sm hg A u y = _ at hy
    rw [hy, show ThinPartAmbientScalarH1.value A ha v (e.symm y) = g (e (e.symm y)) from hval,
      e.apply_symm_apply]

  · have hv := (ambientH1WithGradient Γ h ha A (g ∘ e) hf).property
    have hi := (ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg).quasiMeasurePreserving.ae hv
    filter_upwards [hi] with y hy
    have hu : ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A u = v :=
      (ThinPartSourceH1.h1Equiv Γ h pr e ep sm hg A).apply_symm_apply v
    rw [ThinPartSourceH1.gradient, hu]
    rw [ThinPartSourceTests.pushforward_formula Γ h pr e ep sm,
      ThinPartSourceTests.pushforward_formula Γ h pr e ep sm]
    exact congrArg _ hy

include ep sm hg in
omit ha in
/-- The admitted C¹ gradient pairs against the differential in the original metric. -/
theorem c1_gradient_pair (g : M → ℝ) (hs : ContMDiff P IR 1 g) (y : M) (w : Plane) :
    @inner ℝ (TangentSpace P y) _
      (ThinPartSourceTests.pushforward Γ h e (smoothGradient Γ h (g ∘ e)) y) w =
      (NormedSpace.fromTangentSpace (g y)) (mfderiv P IR g y w) := by
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γ h ha
  have hf : ContMDiff P IR 1 (g ∘ e) :=
    hs.comp ((ThinPartSmoothSource.forward_analytic Γ h pr e ep sm).of_le (by simp))
  let V := ThinPartSourceTests.pushforward Γ h e (smoothGradient Γ h (g ∘ e))
  have hP := ThinPartSourceTests.pullback_inner Γ h pr e ep sm hg V
    (fun _ => w) (e.symm y)
  dsimp only [V] at hP
  rw [ThinPartSourceTests.pullback_pushforward Γ h pr e ep sm,
    ThinPartSourceTests.pullback_inverse_formula Γ h pr e ep sm, e.apply_symm_apply,
    ThinPartAmbientMetric.installed_inner, gradient_pair Γ h ha (g ∘ e) hf] at hP
  have hc := mfderiv_comp_apply_of_eq y (hf.mdifferentiable (by simp) _)
    ((ThinPartSmoothSource.inverse_analytic Γ h pr e ep sm).mdifferentiable (by simp) y) rfl w
  have he : (g ∘ e) ∘ e.symm = g := by funext u; simp
  rw [he] at hc
  exact hP.symm.trans hc.symm

omit ha in
theorem c1_admission (g : M → ℝ) (hs : ContMDiff P IR 1 g) :
    ∃ u : ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A,
      ∀ᵐ y ∂ThinPartSourceVolume.metricVolume Γ h e,
        ThinPartSourceH1.value Γ h pr e ep sm hg A u y = g y := by
  obtain ⟨u, hu, _⟩ := c1_admission_with_gradient Γ h A pr e ep sm hg g hs
  exact ⟨u, hu⟩

end Source

/-- The admitted class has the given representative on the actual Bolza volume. -/
theorem reference_admission (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (f : Space → ℝ) (hf : ContMDiff P IR 1 f) :
    ∃ u : Reference.H1 G A,
      ∀ᵐ p ∂BolzaSpectralInput.nativeVolume G, Reference.value G A u p = f p := by
  letI : CompactSpace Space := CurveAtlas.topology_model.1
  letI := LocalMaximalityModelMetric.bundle (gC := G.metric)
  exact c1_admission G.group G.disjoint A G.projection G.quotient G.projection_eq G.localDiffeo
    (LocalMaximalityCurveDensityRegularity.cover_isometry
      G.metric G.projection G.localDiffeo G.pullback) f hf

end Bolza.KYBall.OctagonTrialC1Admission

#print axioms Bolza.KYBall.OctagonTrialC1Admission.c1_gradient_pair
#print axioms Bolza.KYBall.OctagonTrialC1Admission.c1_admission_with_gradient
#print axioms Bolza.KYBall.OctagonTrialC1Admission.c1_admission
#print axioms Bolza.KYBall.OctagonTrialC1Admission.reference_admission
