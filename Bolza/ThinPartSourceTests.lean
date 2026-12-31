/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartSourceVolume

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceTests
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)

/-- Actual compact C1 vector fields in the supplied original source atlas. -/
structure TestField (M : Type*) [TopologicalSpace M] [ChartedSpace Plane M] [IsManifold P ω M] where
  field : M → Plane
  regular : ContMDiff P (P).tangent 1 (fun y => (⟨y,field y⟩ : TangentBundle P M))
  compact : HasCompactSupport field

section
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
variable (ep : ∀ z, e (ambientProjection Γ z) = pr z) (sm : IsLocalDiffeomorph C P ω pr)
local notation "ha" => ThinPartIsometryAnalytic.groups_analytic Γ
include h ep sm

theorem differentiable :
    letI := chartedSpace Γ h
    e.toOpenPartialHomeomorph.MDifferentiable P P := by
  letI := chartedSpace Γ h
  exact ⟨fun q _ => ((ThinPartSmoothSource.forward_analytic Γ h pr e ep sm).mdifferentiable (by simp) q).mdifferentiableWithinAt,
    fun y _ => ((ThinPartSmoothSource.inverse_analytic Γ h pr e ep sm).mdifferentiable (by simp) y).mdifferentiableWithinAt⟩

theorem tangent_isInvertible (q : Ambient Γ) :
    letI := chartedSpace Γ h
    (mfderiv P P e q).IsInvertible := by
  letI := chartedSpace Γ h
  let L := mfderiv P P e q
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ((differentiable Γ h pr e ep sm).mfderiv_bijective (Set.mem_univ q))).toContinuousLinearEquiv,rfl⟩

theorem inverse_isInvertible (y : M) :
    letI := chartedSpace Γ h
    (mfderiv P P e.symm y).IsInvertible := by
  letI := chartedSpace Γ h
  let L := mfderiv P P e.symm y
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ((differentiable Γ h pr e ep sm).symm.mfderiv_bijective (Set.mem_univ y))).toContinuousLinearEquiv,rfl⟩

def pullback (X : M → Plane) (q : Ambient Γ) : Plane := by
  letI := chartedSpace Γ h
  exact VectorField.mpullback P P e X q

def pushforward (Y : Ambient Γ → Plane) (y : M) : Plane := by
  letI := chartedSpace Γ h
  exact VectorField.mpullback P P e.symm Y y

theorem pullback_forward (X : M → Plane) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    mfderiv P P e q (pullback Γ h e X q) = X (e q) := by
  letI := chartedSpace Γ h
  exact (tangent_isInvertible Γ h pr e ep sm q).self_apply_inverse _

theorem pushforward_inverse (Y : Ambient Γ → Plane) (y : M) :
    letI := chartedSpace Γ h
    mfderiv P P e.symm y (pushforward Γ h e Y y) = Y (e.symm y) := by
  letI := chartedSpace Γ h
  exact (inverse_isInvertible Γ h pr e ep sm y).self_apply_inverse _

theorem forward_inverse_tangent (y : M) (v : Plane) :
    letI := chartedSpace Γ h
    mfderiv P P e (e.symm y) (mfderiv P P e.symm y v) = v := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have he : e ∘ e.symm = id := funext e.apply_symm_apply
  have ht := mfderiv_comp_apply_of_eq y
    ((ThinPartSmoothSource.forward_analytic Γ h pr e ep sm).mdifferentiable (by simp) _)
    ((ThinPartSmoothSource.inverse_analytic Γ h pr e ep sm).mdifferentiable (by simp) y) rfl v
  rw [he,mfderiv_id] at ht
  exact ht.symm

theorem pullback_inverse_formula (X : M → Plane) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    pullback Γ h e X q = mfderiv P P e.symm (e q) (X (e q)) := by
  letI := chartedSpace Γ h
  apply (tangent_isInvertible Γ h pr e ep sm q).injective
  rw [pullback_forward Γ h pr e ep sm]
  have hh := forward_inverse_tangent Γ h pr e ep sm (e q) (X (e q))
  rw [e.symm_apply_apply] at hh
  exact hh.symm

theorem pullback_pushforward (Y : Ambient Γ → Plane) :
    pullback Γ h e (pushforward Γ h e Y) = Y := by
  letI := chartedSpace Γ h
  funext q
  rw [pullback_inverse_formula Γ h pr e ep sm,pushforward_inverse Γ h pr e ep sm,e.symm_apply_apply]

theorem pushforward_pullback (X : M → Plane) :
    pushforward Γ h e (pullback Γ h e X) = X := by
  letI := chartedSpace Γ h
  funext y
  apply (inverse_isInvertible Γ h pr e ep sm y).injective
  rw [pushforward_inverse Γ h pr e ep sm,pullback_inverse_formula Γ h pr e ep sm,e.apply_symm_apply]

theorem pushforward_formula (Y : Ambient Γ → Plane) (y : M) :
    letI := chartedSpace Γ h
    pushforward Γ h e Y y = mfderiv P P e (e.symm y) (Y (e.symm y)) := by
  letI := chartedSpace Γ h
  have hh := pullback_forward Γ h pr e ep sm (pushforward Γ h e Y) (e.symm y)
  rw [pullback_pushforward Γ h pr e ep sm,e.apply_symm_apply] at hh
  exact hh.symm

theorem pullback_C1 (X : M → Plane)
    (hX : ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P M))) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,pullback Γ h e X q⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  exact hX.mpullback_vectorField (ThinPartSmoothSource.forward_analytic Γ h pr e ep sm)
    (tangent_isInvertible Γ h pr e ep sm) (by simp)

theorem pushforward_C1 (Y : Ambient Γ → Plane)
    (hY : letI := chartedSpace Γ h
      letI := analytic_manifold Γ h ha
      ContMDiff P (P).tangent 1 (fun q => (⟨q,Y q⟩ : TangentBundle P (Ambient Γ)))) :
    ContMDiff P (P).tangent 1 (fun y => (⟨y,pushforward Γ h e Y y⟩ : TangentBundle P M)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  exact hY.mpullback_vectorField (ThinPartSmoothSource.inverse_analytic Γ h pr e ep sm)
    (inverse_isInvertible Γ h pr e ep sm) (by simp)

theorem pullback_zero_iff (X : M → Plane) (q : Ambient Γ) : pullback Γ h e X q = 0 ↔ X (e q) = 0 := by
  letI := chartedSpace Γ h
  constructor
  · intro hz
    have hh := pullback_forward Γ h pr e ep sm X q
    rw [hz,map_zero] at hh
    exact hh.symm
  · intro hz
    change (mfderiv P P e q).inverse (X (e q)) = 0
    rw [hz,map_zero]

theorem pullback_compact (X : M → Plane) (hc : HasCompactSupport X) : HasCompactSupport (pullback Γ h e X) := by
  have hs : tsupport (pullback Γ h e X) ⊆ e ⁻¹' tsupport X := by
    apply closure_minimal
    · intro q hq
      apply subset_closure
      exact fun hz => hq ((pullback_zero_iff Γ h pr e ep sm X q).mpr hz)
    · exact (isClosed_tsupport X).preimage e.continuous
  have hK : IsCompact (e.symm '' tsupport X) := hc.isCompact.image e.symm.continuous
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  intro q hq
  exact ⟨e q,hs hq,e.symm_apply_apply q⟩

theorem pushforward_compact (Y : Ambient Γ → Plane) (hc : HasCompactSupport Y) :
    HasCompactSupport (pushforward Γ h e Y) := by
  letI := chartedSpace Γ h
  have hs : tsupport (pushforward Γ h e Y) ⊆ e.symm ⁻¹' tsupport Y := by
    apply closure_minimal
    · intro y hy
      apply subset_closure
      intro hz
      apply hy
      change (mfderiv P P e.symm y).inverse (Y (e.symm y)) = 0
      rw [hz,map_zero]
    · exact (isClosed_tsupport Y).preimage e.symm.continuous
  have hK : IsCompact (e '' tsupport Y) := hc.isCompact.image e.continuous
  apply hK.of_isClosed_subset (isClosed_tsupport _)
  intro y hy
  exact ⟨e.symm y,hs hy,e.apply_symm_apply y⟩

def pullbackTest (X : TestField M) : ThinPartAmbientWeakTests.TestField Γ h ha where
  field := pullback Γ h e X.field
  regular := pullback_C1 Γ h pr e ep sm X.field X.regular
  compact := pullback_compact Γ h pr e ep sm X.field X.compact

def pushforwardTest (Y : ThinPartAmbientWeakTests.TestField Γ h ha) : TestField M where
  field := pushforward Γ h e Y.field
  regular := pushforward_C1 Γ h pr e ep sm Y.field Y.regular
  compact := pushforward_compact Γ h pr e ep sm Y.field Y.compact

theorem tests_surjective (Y : ThinPartAmbientWeakTests.TestField Γ h ha) :
    ∃ X : TestField M, pullback Γ h e X.field = Y.field :=
  ⟨pushforwardTest Γ h pr e ep sm Y,pullback_pushforward Γ h pr e ep sm Y.field⟩

/-- Original scalar tests also transport with their actual C1 regularity and compact support. -/
theorem scalar_test (f : M → ℝ) (hf : ContMDiff P 𝓘(ℝ,ℝ) 1 f) (hc : HasCompactSupport f) :
    letI := chartedSpace Γ h
    ContMDiff P 𝓘(ℝ,ℝ) 1 (f ∘ e) ∧ HasCompactSupport (f ∘ e) := by
  letI := chartedSpace Γ h
  refine ⟨hf.comp ((ThinPartSmoothSource.forward_analytic Γ h pr e ep sm).of_le (by simp)),?_⟩
  exact hc.comp_homeomorph e

/-- The actual original covering in global real Fermi coordinates. -/
def projection (p : Plane) : M := pr (ThinPartFermi.lift 1 p)

theorem projection_eq : projection pr = e ∘ ThinPartAmbientDivergence.projection Γ :=
  funext (fun p => (ep (ThinPartFermi.lift 1 p)).symm)

theorem projection_analytic : ContMDiff P P ω (projection pr) :=
  sm.contMDiff.comp (ThinPartFermiCovering.lift_analytic 1)

theorem projection_tangent (p v : Plane) :
    letI := chartedSpace Γ h
    mfderiv P P (projection pr) p v = mfderiv P P e (ThinPartAmbientDivergence.projection Γ p)
      (mfderiv P P (ThinPartAmbientDivergence.projection Γ) p v) := by
  letI := chartedSpace Γ h
  have ht := mfderiv_comp_apply_of_eq p
    ((ThinPartSmoothSource.forward_analytic Γ h pr e ep sm).mdifferentiable (by simp) _)
    ((ThinPartAmbientDivergence.projection_analytic Γ h ha).mdifferentiable (by simp) p) rfl v
  rw [← projection_eq Γ h pr e ep sm] at ht
  exact ht

theorem projection_isInvertible (p : Plane) : (mfderiv P P (projection pr) p).IsInvertible := by
  letI := chartedSpace Γ h
  have he : mfderiv P P (projection pr) p =
      (mfderiv P P e (ThinPartAmbientDivergence.projection Γ p)).comp
        (mfderiv P P (ThinPartAmbientDivergence.projection Γ) p) := by
    ext v
    exact projection_tangent Γ h pr e ep sm p v
  have hb : Function.Bijective (mfderiv P P (projection pr) p) := by
    rw [he]
    exact ((differentiable Γ h pr e ep sm).mfderiv_bijective (Set.mem_univ _)).comp
      (ThinPartAmbientDivergence.projection_tangent_bijective Γ h ha p)
  exact ⟨(LinearEquiv.ofBijective (mfderiv P P (projection pr) p).toLinearMap hb).toContinuousLinearEquiv,rfl⟩

/-- Literal original-source coordinate vector field, using the actual covering differential inverse. -/
def testField (X : M → Plane) (p : Plane) : Plane := VectorField.mpullback P P (projection pr) X p

theorem testField_eq (X : M → Plane) :
    testField pr X = ThinPartAmbientDivergence.testField Γ h (pullback Γ h e X) := by
  letI := chartedSpace Γ h
  funext p
  apply (projection_isInvertible Γ h pr e ep sm p).injective
  have hl : mfderiv P P (projection pr) p (testField pr X p) = X (projection pr p) :=
    (projection_isInvertible Γ h pr e ep sm p).self_apply_inverse _
  rw [hl,projection_tangent Γ h pr e ep sm,ThinPartAmbientDivergence.testField_forward Γ h ha,
    pullback_forward Γ h pr e ep sm]
  exact congrArg X (congrFun (projection_eq Γ h pr e ep sm) p)

/-- Actual weighted derivative formula on a chosen lift; independence is derived below. -/
def divergence (X : M → Plane) (y : M) : ℝ :=
  ThinPartWeightedDivergence.weightedDivergence (fun p => Real.cosh p.1) (testField pr X)
    (ThinPartFermi.inverse 1 (e.symm y).out)

theorem divergence_pullback (X : M → Plane) (q : Ambient Γ) :
    divergence Γ pr e X (e q) = ThinPartAmbientDivergence.divergence Γ h (pullback Γ h e X) q := by
  unfold divergence ThinPartAmbientDivergence.divergence
  rw [e.symm_apply_apply,testField_eq Γ h pr e ep sm]

theorem divergence_formula (X : M → Plane) : divergence Γ pr e X =
    ThinPartAmbientDivergence.divergence Γ h (pullback Γ h e X) ∘ e.symm := by
  funext y
  have hh := divergence_pullback Γ h pr e ep sm X (e.symm y)
  rw [e.apply_symm_apply] at hh
  exact hh

theorem divergence_projection (X : M → Plane)
    (hX : ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P M))) (p : Plane) :
    divergence Γ pr e X (projection pr p) =
      ThinPartWeightedDivergence.weightedDivergence (fun p => Real.cosh p.1) (testField pr X) p := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  rw [projection_eq Γ h pr e ep sm,Function.comp_apply,divergence_pullback Γ h pr e ep sm,
    ThinPartAmbientDivergence.divergence_projection Γ h ha _ (pullback_C1 Γ h pr e ep sm X hX),
    testField_eq Γ h pr e ep sm]

/-- The original-source weighted divergence is independent of every actual covering lift. -/
theorem divergence_fibers (X : M → Plane)
    (hX : ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P M)))
    (p u : Plane) (he : projection pr p = projection pr u) :
    ThinPartWeightedDivergence.weightedDivergence (fun p => Real.cosh p.1) (testField pr X) p =
      ThinPartWeightedDivergence.weightedDivergence (fun p => Real.cosh p.1) (testField pr X) u := by
  rw [← divergence_projection Γ h pr e ep sm X hX p,← divergence_projection Γ h pr e ep sm X hX u,he]

/-- Every actual original-source Gram chart has the same literal weighted derivative divergence. -/
theorem divergence_chart (X : M → Plane)
    (hX : ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P M))) (z : ℍ) (p : Plane) :
    divergence Γ pr e X ((ThinPartSourceVolume.chart Γ h e z).symm p) =
      ThinPartWeightedDivergence.weightedDivergence (fun p => Real.cosh p.1)
        (VectorField.mpullback P P (ThinPartSourceVolume.chart Γ h e z).symm X) p := by
  have he : ((ThinPartSourceVolume.chart Γ h e z).symm : Plane → M) = projection pr := by
    rw [ThinPartSourceVolume.chart_symm]
    funext u
    change e ((localChart Γ h z).symm u) = pr (ThinPartFermi.lift 1 u)
    rw [localChart_symm]
    exact ep _
  rw [he]
  exact divergence_projection Γ h pr e ep sm X hX p

theorem divergence_pushforward (Y : Ambient Γ → Plane) (y : M) :
    divergence Γ pr e (pushforward Γ h e Y) y = ThinPartAmbientDivergence.divergence Γ h Y (e.symm y) := by
  rw [divergence_formula Γ h pr e ep sm,pullback_pushforward Γ h pr e ep sm]
  rfl

theorem divergence_continuous (X : M → Plane)
    (hX : ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P M))) :
    Continuous (divergence Γ pr e X) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  rw [divergence_formula Γ h pr e ep sm]
  exact (ThinPartAmbientWeakTests.divergence_continuous Γ h ha _ (pullback_C1 Γ h pr e ep sm X hX)).comp e.symm.continuous

theorem divergence_compact (X : TestField M) : HasCompactSupport (divergence Γ pr e X.field) := by
  rw [divergence_formula Γ h pr e ep sm]
  exact (ThinPartAmbientWeakTests.divergence_compact Γ h ha (pullbackTest Γ h pr e ep sm X)).comp_homeomorph e.symm

section Measure
variable [MeasurableSpace M] [BorelSpace M]

/-- The actual inverse tangent map preserves Borel measurability of arbitrary vector-field sections. -/
theorem pullback_measurable (V : M → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable M (TangentBundle P M) inferInstance (borel _) (fun y => (⟨y,V y⟩ : TangentBundle P M)) →
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,pullback Γ h e V q⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : MeasurableSpace (TangentBundle P M) := borel _
  letI : BorelSpace (TangentBundle P M) := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  intro hV
  have hm := ((ThinPartSmoothSource.inverse_analytic Γ h pr e ep sm).continuous_tangentMap (by simp)).measurable.comp
    (hV.comp e.continuous.measurable)
  have he : (fun q => (⟨q,pullback Γ h e V q⟩ : TangentBundle P (Ambient Γ))) =
      fun q => tangentMap P P e.symm (⟨e q,V (e q)⟩ : TangentBundle P M) := by
    funext q
    change (⟨q,pullback Γ h e V q⟩ : TangentBundle P (Ambient Γ)) =
      ⟨e.symm (e q),mfderiv P P e.symm (e q) (V (e q))⟩
    rw [e.symm_apply_apply,pullback_inverse_formula Γ h pr e ep sm]
    rfl
  rw [he]
  exact hm

theorem pushforward_measurable (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun q => (⟨q,V q⟩ : TangentBundle P (Ambient Γ))) →
    @Measurable M (TangentBundle P M) inferInstance (borel _)
      (fun y => (⟨y,pushforward Γ h e V y⟩ : TangentBundle P M)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : MeasurableSpace (TangentBundle P M) := borel _
  letI : BorelSpace (TangentBundle P M) := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  intro hV
  have hm := ((ThinPartSmoothSource.forward_analytic Γ h pr e ep sm).continuous_tangentMap (by simp)).measurable.comp
    (hV.comp e.symm.continuous.measurable)
  have he : (fun y => (⟨y,pushforward Γ h e V y⟩ : TangentBundle P M)) =
      fun y => tangentMap P P e (⟨e.symm y,V (e.symm y)⟩ : TangentBundle P (Ambient Γ)) := by
    funext y
    change (⟨y,pushforward Γ h e V y⟩ : TangentBundle P M) =
      ⟨e (e.symm y),mfderiv P P e (e.symm y) (V (e.symm y))⟩
    rw [e.apply_symm_apply,pushforward_formula Γ h pr e ep sm]
    rfl
  rw [he]
  exact hm

section Metric
variable [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (hg : ∀ (z : ℍ) (v u : TangentSpace C z),
  @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
    upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z u))
include hg

theorem pullback_inner (X V : M → Plane) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    @inner ℝ (TangentSpace P q) _ (pullback Γ h e X q) (pullback Γ h e V q) =
      @inner ℝ (TangentSpace P (e q)) _ (X (e q)) (V (e q)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hh := ThinPartSmoothSource.forward_inner Γ h pr e ep sm hg q (pullback Γ h e X q) (pullback Γ h e V q)
  rw [pullback_forward Γ h pr e ep sm,pullback_forward Γ h pr e ep sm] at hh
  exact hh.symm

theorem pullback_norm (V : M → Plane) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    @norm (TangentSpace P q) _ (pullback Γ h e V q) = @norm (TangentSpace P (e q)) _ (V (e q)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hh := ThinPartSmoothSource.forward_norm Γ h pr e ep sm hg q (pullback Γ h e V q)
  rw [pullback_forward Γ h pr e ep sm] at hh
  exact hh.symm

theorem pullback_energy (V : M → Plane)
    (hE : Integrable (fun y => @norm (TangentSpace P y) _ (V y)^2) (ThinPartSourceVolume.metricVolume Γ h e)) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => @norm (TangentSpace P q) _ (pullback Γ h e V q)^2) (ThinPartAmbientVolume.metricVolume Γ h) ∧
      (∫ q, @norm (TangentSpace P q) _ (pullback Γ h e V q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h) =
        ∫ y, @norm (TangentSpace P y) _ (V y)^2 ∂ThinPartSourceVolume.metricVolume Γ h e := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have he : (fun q => @norm (TangentSpace P q) _ (pullback Γ h e V q)^2) =
      fun q => @norm (TangentSpace P (e q)) _ (V (e q))^2 := by funext q; rw [pullback_norm Γ h pr e ep sm hg]
  rw [he]
  exact ⟨(ThinPartSourceVolume.measurePreserving Γ h pr e ep sm hg).integrable_comp hE.aestronglyMeasurable |>.mpr hE,
    ThinPartSourceVolume.forward_integral Γ h pr e ep sm hg _ hE.aestronglyMeasurable⟩

theorem pushforward_norm (V : Ambient Γ → Plane) (y : M) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    @norm (TangentSpace P y) _ (pushforward Γ h e V y) = @norm (TangentSpace P (e.symm y)) _ (V (e.symm y)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  have hh := pullback_norm Γ h pr e ep sm hg (pushforward Γ h e V) (e.symm y)
  rw [pullback_pushforward Γ h pr e ep sm,e.apply_symm_apply] at hh
  exact hh.symm

theorem pushforward_energy (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => @norm (TangentSpace P q) _ (V q)^2) (ThinPartAmbientVolume.metricVolume Γ h) →
      Integrable (fun y => @norm (TangentSpace P y) _ (pushforward Γ h e V y)^2) (ThinPartSourceVolume.metricVolume Γ h e) ∧
      (∫ y, @norm (TangentSpace P y) _ (pushforward Γ h e V y)^2 ∂ThinPartSourceVolume.metricVolume Γ h e) =
        ∫ q, @norm (TangentSpace P q) _ (V q)^2 ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hE
  have he : (fun y => @norm (TangentSpace P y) _ (pushforward Γ h e V y)^2) =
      fun y => @norm (TangentSpace P (e.symm y)) _ (V (e.symm y))^2 := by
    funext y
    rw [pushforward_norm Γ h pr e ep sm hg]
  rw [he]
  have hp := ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg
  refine ⟨(hp.integrable_comp hE.aestronglyMeasurable).mpr hE,?_⟩
  have hf := hE.aestronglyMeasurable
  rw [← hp.map_eq] at hf ⊢
  exact (integral_map hp.aemeasurable hf).symm

theorem divergence_memLp (X : TestField M) :
    MemLp (divergence Γ pr e X.field) 2 (ThinPartSourceVolume.metricVolume Γ h e) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have hn := ThinPartAmbientWeakTests.divergence_memLp Γ h ha (pullbackTest Γ h pr e ep sm X)
  have he : (fun q => divergence Γ pr e X.field (e q)) =
      ThinPartAmbientDivergence.divergence Γ h (pullback Γ h e X.field) :=
    funext (divergence_pullback Γ h pr e ep sm X.field)
  change MemLp (ThinPartAmbientDivergence.divergence Γ h (pullback Γ h e X.field)) 2
    (ThinPartAmbientVolume.metricVolume Γ h) at hn
  rw [← he] at hn
  exact (ThinPartSourceVolume.forward_memLp_iff Γ h pr e ep sm hg _ 2
    (divergence_continuous Γ h pr e ep sm X.field X.regular).aestronglyMeasurable).mp hn

/-- The original-source installed test norm; no componentwise Euclidean norm is substituted. -/
def normLoad (X : TestField M) (y : M) : ℝ := @norm (TangentSpace P y) _ (X.field y)

theorem normLoad_formula (X : TestField M) : normLoad X =
    ThinPartAmbientWeakTests.normLoad Γ h ha (pullbackTest Γ h pr e ep sm X) ∘ e.symm := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  funext y
  have hh := pullback_norm Γ h pr e ep sm hg X.field (e.symm y)
  rw [e.apply_symm_apply] at hh
  exact hh.symm

theorem normLoad_continuous (X : TestField M) : Continuous (normLoad X) := by
  rw [normLoad_formula Γ h pr e ep sm hg]
  exact (ThinPartAmbientWeakTests.normLoad_continuous Γ h ha (pullbackTest Γ h pr e ep sm X)).comp e.symm.continuous

/-- Original compact C1 tests have derived actual tangent L2 norm loads. -/
theorem normLoad_memLp (X : TestField M) : MemLp (normLoad X) 2 (ThinPartSourceVolume.metricVolume Γ h e) := by
  rw [normLoad_formula Γ h pr e ep sm hg]
  have hp := ThinPartSourceVolume.inverse_measurePreserving Γ h pr e ep sm hg
  have hf := ThinPartAmbientWeakTests.normLoad_memLp Γ h ha (pullbackTest Γ h pr e ep sm X)
  have hfm := hf.aestronglyMeasurable
  rw [← hp.map_eq] at hf hfm
  exact (memLp_map_measure_iff hfm hp.aemeasurable).mp hf

def divergenceL2 (X : TestField M) : Lp ℝ 2 (ThinPartSourceVolume.metricVolume Γ h e) :=
  (divergence_memLp Γ h pr e ep sm hg X).toLp (divergence Γ pr e X.field)

end Metric
end Measure
end

/-- A literal original cyclic source has the nonconstant actual hyperbolic divergence formula. -/
theorem genuine_cyclic_divergence (p : Plane) :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    let ha := ThinPartIsometryAnalytic.groups_analytic Γ
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI := ThinPartAmbientLengthMetric.emetric Γ h ha
    divergence Γ (ambientProjection Γ) (Homeomorph.refl (Ambient Γ)) (ThinPartCollarTangent.cyclicTest 1)
      (ambientProjection Γ (ThinPartFermi.lift 1 p)) = Real.tanh p.1 := by
  dsimp only
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientLengthMetric.emetric Γ h ha
  change ThinPartAmbientDivergence.divergence Γ h (ThinPartCollarTangent.cyclicTest 1)
    (ambientProjection Γ (ThinPartFermi.lift 1 p)) = _
  exact ThinPartAmbientDivergence.genuine_cyclic_divergence (ell := 1) zero_lt_one p

/-- A nonzero actual original-source tangent is not collapsed by the derived pullback. -/
theorem genuine_cyclic_tangent :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    let ha := ThinPartIsometryAnalytic.groups_analytic Γ
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI := ThinPartAmbientLengthMetric.emetric Γ h ha
    let v := mfderiv C P (ambientProjection Γ) UpperHalfPlane.I
      ((ThinPartFermiCovering.complexTangent UpperHalfPlane.I).symm 1)
    pullback Γ h (Homeomorph.refl (Ambient Γ)) (fun _ => v) (ambientProjection Γ UpperHalfPlane.I) ≠ 0 := by
  dsimp only
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientLengthMetric.emetric Γ h ha
  have hh := pullback_zero_iff Γ h (ambientProjection Γ) (Homeomorph.refl (Ambient Γ))
    (fun _ => rfl) (ThinPartSmoothSource.projection_local_diffeomorph Γ h)
    (fun _ => mfderiv C P (ambientProjection Γ) UpperHalfPlane.I
      ((ThinPartFermiCovering.complexTangent UpperHalfPlane.I).symm 1)) (ambientProjection Γ UpperHalfPlane.I)
  intro hz
  exact ThinPartAmbientCharts.genuine_cyclic_tangent 1 (hh.mp hz)

end Bolza.ThinPartSourceTests
