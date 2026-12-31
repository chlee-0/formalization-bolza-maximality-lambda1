/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCollarWeakExtension

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientWeakTests
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- The actual descended divergence is continuous for every actual C1 tangent section. -/
theorem divergence_continuous (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
      Continuous (ThinPartAmbientDivergence.divergence Γ h X) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  have hQ : IsQuotientMap (ambientProjection Γ) := isQuotientMap_quotient_mk' (s := ambientOrbit Γ)
  apply hQ.continuous_iff.mpr
  have he : ThinPartAmbientDivergence.divergence Γ h X ∘ ambientProjection Γ =
      ThinPartWeightedDivergence.weightedDivergence (fun p => Real.cosh p.1)
        (ThinPartAmbientDivergence.testField Γ h X) ∘ inverse 1 := by
    funext z
    have hh := ThinPartAmbientDivergence.divergence_projection Γ h ha X hX (inverse 1 z)
    simpa only [Function.comp_apply,ThinPartAmbientDivergence.projection,inverse_right 1 one_ne_zero] using hh
  rw [he]
  exact (ThinPartWeightedDivergence.weightedDivergence_continuous _ (by fun_prop) _
    (ThinPartAmbientDivergence.testField_C1 Γ h ha X hX) (fun p => ne_of_gt (Real.cosh_pos _))).comp
      (homeomorph 1 one_ne_zero).symm.continuous

/-- The literal weighted coordinate divergence vanishes when the actual field vanishes nearby. -/
theorem weighted_zero_local (rho : Plane → ℝ) (V : Plane → Plane) (p : Plane)
    (hz : V =ᶠ[nhds p] 0) : ThinPartWeightedDivergence.weightedDivergence rho V p = 0 := by
  have h1 : (fun z => (rho z • V z).1) =ᶠ[nhds p] 0 := by
    filter_upwards [hz] with z hz
    rw [hz]
    simp
  have h2 : (fun z => (rho z • V z).2) =ᶠ[nhds p] 0 := by
    filter_upwards [hz] with z hz
    rw [hz]
    simp
  unfold ThinPartWeightedDivergence.weightedDivergence ThinPartWeightedDivergence.divergence
  rw [h1.fderiv_eq,h2.fderiv_eq]
  simp

/-- This support law concerns the actual tangent field zero, not arbitrary coordinate continuity. -/
theorem divergence_support (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    Function.support (ThinPartAmbientDivergence.divergence Γ h X) ⊆ tsupport X := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX q hq
  by_contra hn
  let p := inverse 1 q.out
  have hp : ThinPartAmbientDivergence.projection Γ p = q := by
    change ambientProjection Γ (lift 1 (inverse 1 q.out)) = q
    rw [inverse_right 1 one_ne_zero]
    exact Quotient.out_eq _
  have he : (fun v => X (ThinPartAmbientDivergence.projection Γ v)) =ᶠ[nhds p] 0 := by
    have hc : Tendsto (ThinPartAmbientDivergence.projection Γ) (nhds p) (nhds q) := by
      rw [← hp]
      exact (ThinPartAmbientDivergence.projection_analytic Γ h ha).continuous.continuousAt
    have ht := (notMem_tsupport_iff_eventuallyEq.mp hn).comp_tendsto hc
    filter_upwards [ht] with v hv
    exact hv
  have hz : ThinPartAmbientDivergence.testField Γ h X =ᶠ[nhds p] 0 := by
    filter_upwards [he] with v hv
    change (mfderiv P P (ThinPartAmbientDivergence.projection Γ) v).inverse
      (X (ThinPartAmbientDivergence.projection Γ v)) = 0
    change X (ThinPartAmbientDivergence.projection Γ v) = 0 at hv
    rw [hv,map_zero]
  apply hq
  rw [← hp,ThinPartAmbientDivergence.divergence_projection Γ h ha X hX]
  exact weighted_zero_local _ _ p hz

/-- Actual compact C1 tangent tests: no L2 or divergence estimates are part of the data. -/
structure TestField (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) where
  field : Ambient Γ → Plane
  regular : letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,field q⟩ : TangentBundle P (Ambient Γ)))
  compact : HasCompactSupport field

def normLoad (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha) (q : Ambient Γ) : ℝ := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact @norm (TangentSpace P q) _ (X.field q)

/-- Actual installed fiber norm square has derived C1 regularity. -/
theorem norm_sq_C1 (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (𝓘(ℝ,ℝ)) 1 (fun q => normLoad Γ h ha X q^2) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartAmbientMetric.analytic_bundle Γ h ha
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun q : Ambient Γ => TangentSpace P q) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hi : ContMDiff P (𝓘(ℝ,ℝ)) 1
      (fun q => @inner ℝ (TangentSpace P q) _ (X.field q) (X.field q)) :=
    ContMDiff.inner_bundle (IB := P) (F := Plane) (E := fun q : Ambient Γ => TangentSpace P q)
      (b := id) X.regular X.regular
  have he : (fun q => normLoad Γ h ha X q^2) =
      fun q => @inner ℝ (TangentSpace P q) _ (X.field q) (X.field q) := by
    funext q
    change (@norm (TangentSpace P q) _ (X.field q))^2 = _
    exact (real_inner_self_eq_norm_sq (F := TangentSpace P q) (X.field q)).symm
  rw [he]
  exact hi

theorem normLoad_continuous (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha) :
    Continuous (normLoad Γ h ha X) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hc : Continuous (fun q => Real.sqrt (normLoad Γ h ha X q^2)) :=
    Real.continuous_sqrt.comp (norm_sq_C1 Γ h ha X).continuous
  have he : (fun q => Real.sqrt (normLoad Γ h ha X q^2)) = normLoad Γ h ha X := by
    funext q
    apply Real.sqrt_sq
    change 0 ≤ @norm (TangentSpace P q) _ (X.field q)
    exact @norm_nonneg (TangentSpace P q) _ (X.field q)
  rwa [he] at hc

theorem normLoad_support (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha) :
    Function.support (normLoad Γ h ha X) ⊆ tsupport X.field := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro q hq
  by_contra hn
  have hz : X.field q = 0 := by
    by_contra hz
    exact hn (subset_tsupport X.field hz)
  apply hq
  change @norm (TangentSpace P q) _ (X.field q) = 0
  rw [hz]
  exact norm_zero

theorem normLoad_compact (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha) :
    HasCompactSupport (normLoad Γ h ha X) := X.compact.mono' (normLoad_support Γ h ha X)

theorem divergence_compact (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha) :
    HasCompactSupport (ThinPartAmbientDivergence.divergence Γ h X.field) :=
  X.compact.mono' (divergence_support Γ h ha X.field X.regular)

/-- Local finiteness gives actual L2 for compact continuous scalars, without total area assumptions. -/
theorem compact_memLp (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (f : Ambient Γ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := ThinPartAmbientVolume.metricVolume_locallyFinite Γ h ha
  apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
  have hf2 : Continuous (fun q => f q^2) := by fun_prop
  have hc2 : HasCompactSupport (fun q => f q^2) := by
    simpa only [Function.comp_def] using hc.comp_left (g := fun r : ℝ => r^2) (by norm_num)
  exact hf2.integrable_of_hasCompactSupport hc2

theorem normLoad_memLp (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha) :
    MemLp (normLoad Γ h ha X) 2 (ThinPartAmbientVolume.metricVolume Γ h) :=
  compact_memLp Γ h ha _ (normLoad_continuous Γ h ha X) (normLoad_compact Γ h ha X)

theorem divergence_memLp (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha) :
    MemLp (ThinPartAmbientDivergence.divergence Γ h X.field) 2 (ThinPartAmbientVolume.metricVolume Γ h) :=
  compact_memLp Γ h ha _ (divergence_continuous Γ h ha X.field X.regular) (divergence_compact Γ h ha X)

/-- The complete value L2 space already has a genuine divergence test load. -/
def divergenceL2 (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha) :
    Lp ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h) :=
  (divergence_memLp Γ h ha X).toLp (ThinPartAmbientDivergence.divergence Γ h X.field)

/-- The scalar-value part of a weak graph constraint is continuous on the actual L2 space. -/
def valueFunctional (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha) :
    Lp ℝ 2 (ThinPartAmbientVolume.metricVolume Γ h) →L[ℝ] ℝ := innerSL ℝ (divergenceL2 Γ h ha X)

/-- The value constraint is the actual divergence integral against every actual L2 representative. -/
theorem valueFunctional_apply (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : TestField Γ h ha)
    (f : Ambient Γ → ℝ) (hf : MemLp f 2 (ThinPartAmbientVolume.metricVolume Γ h)) :
    valueFunctional Γ h ha X (hf.toLp f) =
      ∫ q, ThinPartAmbientDivergence.divergence Γ h X.field q*f q ∂ThinPartAmbientVolume.metricVolume Γ h := by
  change inner ℝ (divergenceL2 Γ h ha X) (hf.toLp f) = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(divergence_memLp Γ h ha X).coeFn_toLp,hf.coeFn_toLp] with q hq hq'
  change (divergenceL2 Γ h ha X) q = ThinPartAmbientDivergence.divergence Γ h X.field q at hq
  rw [hq,hq']
  simp [mul_comm]

variable (ell : ℝ) [NeZero ell]

/-- Transport a genuine compact C1 cylinder bump test through the actual cyclic analytic inverse. -/
def cyclicField : Ambient (periodGroup ell) → Plane := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  exact VectorField.mpullback P P (cyclicHomeomorph ell).symm (ThinPartFermiWeakGraph.genuineTest ell).field

theorem cyclicField_C1 :
    letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
    letI := analytic_manifold (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
    ContMDiff P (P).tangent 1 (fun y => (⟨y,cyclicField ell y⟩ : TangentBundle P (Ambient (periodGroup ell)))) := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  letI := analytic_manifold (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
  exact (ThinPartFermiWeakGraph.genuineTest ell).regular.mpullback_vectorField
    (ThinPartCollarTangent.cyclic_inverse_analytic ell) (ThinPartCollarTangent.cyclic_inverse_isInvertible ell) (by simp)

theorem cyclicField_compact : HasCompactSupport (cyclicField ell) := by
  have hc : HasCompactSupport (ThinPartFermiWeakGraph.genuineTest ell).field := by
    apply (ThinPartFermiWeakGraph.genuineTest ell).compact.mono'
    intro q hq
    by_contra hn
    have hz : ThinPartFermiWeakTests.components ell (ThinPartFermiWeakGraph.genuineTest ell).field q = 0 := by
      by_contra hz
      exact hn (subset_tsupport _ hz)
    apply hq
    apply (ThinPartFermiTangent.globalCoordinates ell q).injective
    exact hz.trans (map_zero _).symm
  apply (hc.comp_isClosedEmbedding (cyclicHomeomorph ell).symm.isClosedEmbedding).mono'
  intro y hy
  by_contra hn
  have hz : (ThinPartFermiWeakGraph.genuineTest ell).field ((cyclicHomeomorph ell).symm y) = 0 := by
    by_contra hz
    exact hn (subset_tsupport _ hz)
  apply hy
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  change (mfderiv P P (cyclicHomeomorph ell).symm y).inverse
    ((ThinPartFermiWeakGraph.genuineTest ell).field ((cyclicHomeomorph ell).symm y)) = 0
  rw [hz,map_zero]

def cyclicTest : TestField (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell) :=
  ⟨cyclicField ell,cyclicField_C1 ell,cyclicField_compact ell⟩

theorem cyclicField_pullback (q : ThinPartFermiQuotient.Space ell) :
    ThinPartCollarTangent.pullback ell (periodGroup ell) (cyclic_localDisjoint ell) le_rfl (cyclicField ell) q =
      (ThinPartFermiWeakGraph.genuineTest ell).field q := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  apply (ThinPartCollarTangent.tangent_isInvertible ell (periodGroup ell) (cyclic_localDisjoint ell)
    (cyclic_analytic ell) le_rfl q).injective
  rw [ThinPartCollarTangent.pullback_forward ell (periodGroup ell) (cyclic_localDisjoint ell)
    (cyclic_analytic ell) le_rfl (cyclicField ell) q]
  apply (ThinPartCollarTangent.cyclic_inverse_isInvertible ell ((cyclicHomeomorph ell) q)).injective
  change mfderiv P P (cyclicHomeomorph ell).symm ((cyclicHomeomorph ell) q)
    ((mfderiv P P (cyclicHomeomorph ell).symm ((cyclicHomeomorph ell) q)).inverse
      ((ThinPartFermiWeakGraph.genuineTest ell).field ((cyclicHomeomorph ell).symm ((cyclicHomeomorph ell) q)))) = _
  rw [(ThinPartCollarTangent.cyclic_inverse_isInvertible ell _).self_apply_inverse,
    ThinPartCollarTangent.cyclic_inverse_tangent ell,Homeomorph.symm_apply_apply]

/-- A genuine compact ambient C1 test has installed norm square one at an actual core point. -/
theorem genuine_unit_test :
    normLoad (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell) (cyclicTest ell)
      ((cyclicHomeomorph ell) (ThinPartFermiTangent.parameter ell (0,0)))^2 = 1 := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  letI := analytic_manifold (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
  letI : RiemannianBundle (fun q : Ambient (periodGroup ell) => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
  let q := ThinPartFermiTangent.parameter ell (0,0)
  have ht := ThinPartCollarTangent.pullback_metric ell (periodGroup ell) (cyclic_localDisjoint ell)
    (cyclic_analytic ell) le_rfl (cyclicField ell) (cyclicField ell) q
  rw [cyclicField_pullback] at ht
  have hF : ambientMap ell (periodGroup ell) le_rfl q = (cyclicHomeomorph ell) q := rfl
  rw [hF] at ht
  change @norm (TangentSpace P ((cyclicHomeomorph ell) q)) _ (cyclicField ell ((cyclicHomeomorph ell) q))^2 = 1
  rw [← real_inner_self_eq_norm_sq,ThinPartAmbientMetric.installed_inner,← ht]
  have hu := ThinPartFermiWeakGraph.genuineTest_unit ell
  change ThinPartFermiTangent.globalCoordinates ell q ((ThinPartFermiWeakGraph.genuineTest ell).field q) = (1,0) at hu
  unfold ThinPartFermiTangent.fiberMetric
  rw [hu]
  simp [ThinPartCollarCylinder.metric]

end Bolza.ThinPartAmbientWeakTests
