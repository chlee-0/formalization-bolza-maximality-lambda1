/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartCollarVolume
public import Mathlib.Geometry.Manifold.VectorField.Pullback

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCollarTangent
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold
open ThinPartFermi ThinPartFermiQuotient ThinPartFermiTangent
open ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable (ell : ℝ) [NeZero ell] (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- Actual tangent bijectivity supplies the invertibility required by the library pullback. -/
theorem tangent_isInvertible (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (q : Space ell) :
    letI := chartedSpace Γ h
    (mfderiv P P (ambientMap ell Γ hΓ) q).IsInvertible := by
  letI := chartedSpace Γ h
  let L := mfderiv P P (ambientMap ell Γ hΓ) q
  let e := (LinearEquiv.ofBijective L.toLinearMap (ambientMap_tangent_bijective Γ h ha ell hΓ q)).toContinuousLinearEquiv
  exact ⟨e,rfl⟩

/-- The actual library tangent pullback along the globally defined analytic descended map. -/
def pullback (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ)
    (X : Ambient Γ → Plane) (q : Space ell) : TangentSpace P q := by
  letI := chartedSpace Γ h
  exact VectorField.mpullback P P (ambientMap ell Γ hΓ) X q

theorem pullback_apply (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ)
    (X : Ambient Γ → Plane) (q : Space ell) :
    letI := chartedSpace Γ h
    pullback ell Γ h hΓ X q =
      (mfderiv P P (ambientMap ell Γ hΓ) q).inverse (X (ambientMap ell Γ hΓ q)) := rfl

/-- No zero-valued noninvertible fallback occurs for this actual pullback. -/
theorem pullback_forward (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (X : Ambient Γ → Plane) (q : Space ell) :
    letI := chartedSpace Γ h
    mfderiv P P (ambientMap ell Γ hΓ) q (pullback ell Γ h hΓ X q) = X (ambientMap ell Γ hΓ q) := by
  letI := chartedSpace Γ h
  rw [pullback_apply]
  exact (tangent_isInvertible ell Γ h ha hΓ q).self_apply_inverse _

/-- Actual global C1 ambient tangent sections pull back to actual global C1 cylinder sections. -/
theorem pullback_C1 (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ)
    (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    ContMDiff P (P).tangent 1 (fun q => (⟨q,pullback ell Γ h hΓ X q⟩ : TangentBundle P (Space ell))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  exact hX.mpullback_vectorField (ambientMap_analytic Γ h ha ell hΓ)
    (tangent_isInvertible ell Γ h ha hΓ) (by simp)

/-- The pulled-back sections have derived globally C1 actual Fermi coordinate components. -/
theorem pullback_components_C1 (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    ContMDiff P P 1 (ThinPartFermiWeakTests.components ell (pullback ell Γ h hΓ X)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  exact ThinPartFermiWeakTests.components_contMDiff ell _ (pullback_C1 ell Γ h ha hΓ X hX)

/-- Actual full metric pairing of two arbitrary pulled-back tangent fields. -/
theorem pullback_metric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ)
    (X Y : Ambient Γ → Plane) (q : Space ell) :
    letI := chartedSpace Γ h
    fiberMetric ell q (pullback ell Γ h hΓ X q) (pullback ell Γ h hΓ Y q) =
      ThinPartAmbientMetric.metricMap Γ h ha (ambientMap ell Γ hΓ q)
        (X (ambientMap ell Γ hΓ q)) (Y (ambientMap ell Γ hΓ q)) := by
  letI := chartedSpace Γ h
  have ht := ThinPartAmbientMetric.metric_cylinder Γ h ha ell hΓ q
    (pullback ell Γ h hΓ X q) (pullback ell Γ h hΓ Y q)
  rw [pullback_forward ell Γ h ha hΓ X q,pullback_forward ell Γ h ha hΓ Y q] at ht
  exact ht.symm

/-- Mixed actual tangent pairing identifies the pushed collar direction against an ambient test. -/
theorem mixed_metric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ)
    (X : Ambient Γ → Plane) (q : Space ell) (v : TangentSpace P q) :
    letI := chartedSpace Γ h
    ThinPartAmbientMetric.metricMap Γ h ha (ambientMap ell Γ hΓ q)
      (mfderiv P P (ambientMap ell Γ hΓ) q v) (X (ambientMap ell Γ hΓ q)) =
      fiberMetric ell q v (pullback ell Γ h hΓ X q) := by
  letI := chartedSpace Γ h
  have ht := ThinPartAmbientMetric.metric_cylinder Γ h ha ell hΓ q v (pullback ell Γ h hΓ X q)
  rw [pullback_forward ell Γ h ha hΓ X q] at ht
  exact ht

/-- Actual pushed literal trial-field square is the existing radial-gradient square. -/
theorem pushed_trial_square (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (w : ℝ) (q : Space ell) :
    letI := chartedSpace Γ h
    let v := mfderiv P P (ambientMap ell Γ hΓ) q (trialGradient ell w q)
    ThinPartAmbientMetric.metricMap Γ h ha (ambientMap ell Γ hΓ q) v v =
      (radialGradient ell (NeZero.ne ell) w q)^2 := by
  letI := chartedSpace Γ h
  exact (ThinPartAmbientMetric.metric_cylinder Γ h ha ell hΓ q _ _).trans
    (trialGradient_energy ell w q)

/-- Actual weak identity for every pulled-back global C1 ambient test, still integrated on the cylinder. -/
theorem weak_pullback_pairing (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (w : ℝ) (hw : 0 < w) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    (∫ q, trial ell (NeZero.ne ell) w q*
      ThinPartFermiWeakTests.divergence ell (pullback ell Γ h hΓ X) q
      ∂ThinPartFermiMetricVolume.metricVolume ell) =
    -(∫ q, ThinPartAmbientMetric.metricMap Γ h ha (ambientMap ell Γ hΓ q)
      (mfderiv P P (ambientMap ell Γ hΓ) q (trialGradient ell w q))
      (X (ambientMap ell Γ hΓ q)) ∂ThinPartFermiMetricVolume.metricVolume ell) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have ht := ThinPartFermiWeakTests.weak_manifold_pairing ell hell w hw
    (pullback ell Γ h hΓ X) (pullback_C1 ell Γ h ha hΓ X hX)
  simp_rw [mixed_metric,ThinPartFermiRiemannian.installed_inner] at ht ⊢
  exact ht

/-- The pulled-back divergence term is genuinely integrable. -/
theorem pullback_trial_product_integrable (hell : 0 < ell) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ) (w : ℝ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    Integrable (fun q => trial ell (NeZero.ne ell) w q*
      ThinPartFermiWeakTests.divergence ell (pullback ell Γ h hΓ X) q)
      (ThinPartFermiMetricVolume.metricVolume ell) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  exact ThinPartFermiWeakTests.trial_product_integrable ell hell w _
    (ThinPartFermiWeakTests.divergence_continuous ell _ (pullback_C1 ell Γ h ha hΓ X hX))

/-- The actual mixed ambient test pairing is integrable on the cylinder. -/
theorem pullback_gradient_pairing_integrable (hell : 0 < ell) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ) (w : ℝ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun y => (⟨y,X y⟩ : TangentBundle P (Ambient Γ))) →
    Integrable (fun q => ThinPartAmbientMetric.metricMap Γ h ha (ambientMap ell Γ hΓ q)
      (mfderiv P P (ambientMap ell Γ hΓ) q (trialGradient ell w q))
      (X (ambientMap ell Γ hΓ q))) (ThinPartFermiMetricVolume.metricVolume ell) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  letI : RiemannianBundle (fun q : Space ell => TangentSpace P q) := ThinPartFermiRiemannian.bundle ell
  have ht := ThinPartFermiWeakTests.gradient_pairing_integrable ell hell w
    (pullback ell Γ h hΓ X) (pullback_C1 ell Γ h ha hΓ X hX)
  simp_rw [mixed_metric,ThinPartFermiRiemannian.installed_inner] at ht ⊢
  exact ht

/-- The genuine cyclic homeomorphism has an actual analytic inverse from the derived local branches. -/
theorem cyclic_inverse_analytic :
    letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
    ContMDiff P P ω (cyclicHomeomorph ell).symm := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  letI := analytic_manifold (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
  intro y
  have hy := ThinPartAmbientMetric.preferred_source (periodGroup ell) (cyclic_localDisjoint ell) y
  have ht := cylinderBranch_analytic (periodGroup ell) (cyclic_localDisjoint ell)
    (cyclic_analytic ell) ell y.out y hy
  apply ht.congr_of_eventuallyEq
  filter_upwards [(branch (periodGroup ell) (cyclic_localDisjoint ell) y.out).open_source.mem_nhds hy] with z hz
  apply (cyclicHomeomorph ell).injective
  change ambientMap ell (periodGroup ell) le_rfl ((cyclicHomeomorph ell).symm z) =
    ambientMap ell (periodGroup ell) le_rfl (cylinderBranch (periodGroup ell) (cyclic_localDisjoint ell) ell y.out z)
  rw [cylinderBranch_section (periodGroup ell) (cyclic_localDisjoint ell) ell le_rfl y.out z hz]
  exact (cyclicHomeomorph ell).apply_symm_apply z

/-- Actual inverse differentiation gives an invertible derivative for the genuine cyclic inverse. -/
theorem cyclic_inverse_isInvertible (y : Ambient (periodGroup ell)) :
    letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
    (mfderiv P P (cyclicHomeomorph ell).symm y).IsInvertible := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  letI := analytic_manifold (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
  let e := cyclicHomeomorph ell
  have hf : ContMDiff P P ω e := ambientMap_analytic (periodGroup ell) (cyclic_localDisjoint ell)
    (cyclic_analytic ell) ell le_rfl
  have hg := cyclic_inverse_analytic ell
  have hfg : (e : Space ell → Ambient (periodGroup ell)) ∘ e.symm = id := funext e.apply_symm_apply
  have hgf : (e.symm : Ambient (periodGroup ell) → Space ell) ∘ e = id := funext e.symm_apply_apply
  have h1 := mfderiv_comp y (hf.mdifferentiable (by simp) (e.symm y)) (hg.mdifferentiable (by simp) y)
  have h2 := mfderiv_comp (e.symm y) (hg.mdifferentiable (by simp) (e (e.symm y)))
    (hf.mdifferentiable (by simp) (e.symm y))
  rw [hfg,mfderiv_id] at h1
  rw [hgf,mfderiv_id,e.apply_symm_apply] at h2
  exact ContinuousLinearMap.IsInvertible.of_inverse h2.symm h1.symm

/-- Exact inverse tangent cancellation in the genuine cyclic model. -/
theorem cyclic_inverse_tangent (q : Space ell) (v : TangentSpace P q) :
    letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
    mfderiv P P (cyclicHomeomorph ell).symm ((cyclicHomeomorph ell) q)
      (mfderiv P P (ambientMap ell (periodGroup ell) le_rfl) q v) = v := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  letI := analytic_manifold (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
  have hf := (ambientMap_analytic (periodGroup ell) (cyclic_localDisjoint ell)
    (cyclic_analytic ell) ell le_rfl).mdifferentiable (by simp) q
  have hg := (cyclic_inverse_analytic ell).mdifferentiable (by simp) ((cyclicHomeomorph ell) q)
  have he : ((cyclicHomeomorph ell).symm : Ambient (periodGroup ell) → Space ell) ∘
      (cyclicHomeomorph ell : Space ell → Ambient (periodGroup ell)) = id := funext (cyclicHomeomorph ell).symm_apply_apply
  have ht := mfderiv_comp_apply q hg hf v
  rw [he,mfderiv_id] at ht
  exact ht.symm

/-- A genuine nonzero global C1 ambient test obtained from the actual analytic cyclic inverse. -/
def cyclicTest : Ambient (periodGroup ell) → Plane := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  exact VectorField.mpullback P P (cyclicHomeomorph ell).symm (radialFrame ell)

theorem cyclicTest_C1 :
    letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
    letI := analytic_manifold (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
    ContMDiff P (P).tangent 1 (fun y => (⟨y,cyclicTest ell y⟩ : TangentBundle P (Ambient (periodGroup ell)))) := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  letI := analytic_manifold (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
  exact (ThinPartFermiWeakTests.radialFrame_C1 ell).mpullback_vectorField (cyclic_inverse_analytic ell)
    (cyclic_inverse_isInvertible ell) (by simp)

/-- The genuine ambient test pulls back to the literal unit radial frame everywhere. -/
theorem cyclicTest_pullback (q : Space ell) :
    pullback ell (periodGroup ell) (cyclic_localDisjoint ell) le_rfl (cyclicTest ell) q = radialFrame ell q := by
  letI := chartedSpace (periodGroup ell) (cyclic_localDisjoint ell)
  apply (tangent_isInvertible ell (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell) le_rfl q).injective
  rw [pullback_forward ell (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell) le_rfl (cyclicTest ell) q]
  apply (cyclic_inverse_isInvertible ell ((cyclicHomeomorph ell) q)).injective
  change mfderiv P P (cyclicHomeomorph ell).symm ((cyclicHomeomorph ell) q)
      ((mfderiv P P (cyclicHomeomorph ell).symm ((cyclicHomeomorph ell) q)).inverse
        (radialFrame ell ((cyclicHomeomorph ell).symm ((cyclicHomeomorph ell) q)))) = _
  rw [(cyclic_inverse_isInvertible ell _).self_apply_inverse,cyclic_inverse_tangent,
    Homeomorph.symm_apply_apply]

/-- Actual unit norm at the core for the nonzero genuine ambient C1 test. -/
theorem genuine_cyclic_test_unit :
    ThinPartAmbientMetric.metricMap (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
      (ambientProjection (periodGroup ell) UpperHalfPlane.I)
      (cyclicTest ell (ambientProjection (periodGroup ell) UpperHalfPlane.I))
      (cyclicTest ell (ambientProjection (periodGroup ell) UpperHalfPlane.I)) = 1 := by
  have ht := pullback_metric ell (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)
    le_rfl (cyclicTest ell) (cyclicTest ell) (quotientMap ell UpperHalfPlane.I)
  rw [cyclicTest_pullback,ambientMap_mk] at ht
  rw [← ht,radialFrame,field_metric]
  simp [ThinPartCollarCylinder.metric]

/-- Actual installed ambient norm of the derivative-pushed literal trial field. -/
theorem pushed_trial_norm_sq (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (w : ℝ) (q : Space ell) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun y : Ambient Γ => TangentSpace P y) := ThinPartAmbientMetric.bundle Γ h ha
    ‖(mfderiv P P (ambientMap ell Γ hΓ) q (trialGradient ell w q) :
      TangentSpace P (ambientMap ell Γ hΓ q))‖^2 = (radialGradient ell (NeZero.ne ell) w q)^2 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun y : Ambient Γ => TangentSpace P y) := ThinPartAmbientMetric.bundle Γ h ha
  rw [← real_inner_self_eq_norm_sq]
  exact pushed_trial_square ell Γ h ha hΓ w q

/-- The installed ambient pushed norm square is genuinely integrable over the cylinder. -/
theorem pushed_trial_energy_integrable (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (w : ℝ) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun y : Ambient Γ => TangentSpace P y) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => ‖(mfderiv P P (ambientMap ell Γ hΓ) q (trialGradient ell w q) :
      TangentSpace P (ambientMap ell Γ hΓ q))‖^2) (ThinPartFermiMetricVolume.metricVolume ell) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun y : Ambient Γ => TangentSpace P y) := ThinPartAmbientMetric.bundle Γ h ha
  simp_rw [pushed_trial_norm_sq]
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell]
  have hm := radialGradient_memLp ell hell w
  exact (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mp hm

/-- Exact installed ambient pushed energy, with the integration domain still the cylinder. -/
theorem pushed_trial_energy (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (w : ℝ) (hw : 0 < w) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun y : Ambient Γ => TangentSpace P y) := ThinPartAmbientMetric.bundle Γ h ha
    (∫ q, ‖(mfderiv P P (ambientMap ell Γ hΓ) q (trialGradient ell w q) :
      TangentSpace P (ambientMap ell Γ hΓ q))‖^2 ∂ThinPartFermiMetricVolume.metricVolume ell) =
      ell*(∫ r in -w..w, deriv (ThinPartCollarIntegrals.psi w) r^2*Real.cosh r) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun y : Ambient Γ => TangentSpace P y) := ThinPartAmbientMetric.bundle Γ h ha
  simp_rw [pushed_trial_norm_sq]
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell]
  exact radial_energy ell hell w hw

end Bolza.ThinPartCollarTangent
