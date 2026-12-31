/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartWeightedDivergence

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientDivergence
open Topology MeasureTheory Set Filter
open scoped UpperHalfPlane ENNReal ContDiff Manifold
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
local notation "C" => 𝓘(ℝ, ℂ)
open ThinPartWeightedDivergence hiding Plane
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- The actual global real Fermi parametrization of the ambient orbit quotient. -/
def projection (p : Plane) : Ambient Γ := ambientProjection Γ (lift 1 p)

theorem projection_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    ContMDiff P P ω (projection Γ) := by
  letI := chartedSpace Γ h
  exact (ThinPartAmbientCharts.projection_analytic Γ h ha).comp (ThinPartFermiCovering.lift_analytic 1)

theorem projection_tangent_bijective (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (p : Plane) :
    letI := chartedSpace Γ h
    Function.Bijective (mfderiv P P (projection Γ) p) := by
  letI := chartedSpace Γ h
  have ht := mfderiv_comp p
    ((ThinPartAmbientCharts.projection_analytic Γ h ha).mdifferentiable (by simp) (lift 1 p))
    ((ThinPartFermiCovering.lift_analytic 1).mdifferentiable (by simp) p)
  change mfderiv P P (projection Γ) p = _ at ht
  rw [ht]
  exact (ThinPartAmbientCharts.projection_tangent_bijective Γ h ha _).comp
    (ThinPartFermiCovering.liftTangent 1 p).bijective

theorem projection_metric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (p v w : Plane) :
    letI := chartedSpace Γ h
    ThinPartAmbientMetric.metricMap Γ h ha (projection Γ p)
      (mfderiv P P (projection Γ) p v) (mfderiv P P (projection Γ) p w) =
      ThinPartCollarCylinder.metric 1 p.1 v w := by
  letI := chartedSpace Γ h
  have he : ((localChart Γ h (lift 1 p)).symm : Plane → Ambient Γ) = projection Γ :=
    funext (localChart_symm Γ h _)
  rw [← he]
  exact ThinPartAmbientMetric.metric_chart Γ h ha (lift 1 p) p v w

/-- Conjugate an actual native deck isometry by the actual scale-one Fermi homeomorphism. -/
def deck (g : Γ) : Plane ≃ₜ Plane :=
  ((homeomorph 1 one_ne_zero).trans (g : ℍ ≃ᵢ ℍ).toHomeomorph).trans
    (homeomorph 1 one_ne_zero).symm

theorem deck_apply (g : Γ) (p : Plane) : deck Γ g p = inverse 1 ((g : ℍ ≃ᵢ ℍ) (lift 1 p)) := rfl

theorem deck_inverse (g : Γ) : (deck Γ g).symm = deck Γ g⁻¹ := by
  apply Homeomorph.ext
  intro p
  change inverse 1 ((g : ℍ ≃ᵢ ℍ).symm (lift 1 p)) = inverse 1 (((g⁻¹ : Γ) : ℍ ≃ᵢ ℍ) (lift 1 p))
  rfl

theorem deck_analytic (ha : AnalyticAction Γ) (g : Γ) : ContDiff ℝ ω (deck Γ g) := by
  exact contMDiff_iff_contDiff.mp
    ((ThinPartFermiCovering.inverse_analytic 1).comp
      ((ha g).comp (ThinPartFermiCovering.lift_analytic 1)))

theorem projection_deck (g : Γ) (p : Plane) : projection Γ (deck Γ g p) = projection Γ p := by
  change ambientProjection Γ (lift 1 (inverse 1 ((g : ℍ ≃ᵢ ℍ) (lift 1 p)))) = _
  rw [inverse_right 1 one_ne_zero,projection_invariant]
  rfl

/-- Differentiating actual projection invariance gives the literal deck tangent law. -/
theorem projection_deck_tangent (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (g : Γ) (p v : Plane) :
    letI := chartedSpace Γ h
    mfderiv P P (projection Γ) (deck Γ g p) (fderiv ℝ (deck Γ g) p v) =
      mfderiv P P (projection Γ) p v := by
  letI := chartedSpace Γ h
  have he : projection Γ ∘ deck Γ g = projection Γ := funext (projection_deck Γ g)
  have ht := mfderiv_comp_apply_of_eq p
    ((projection_analytic Γ h ha).mdifferentiable (by simp) _)
    ((deck_analytic Γ ha g).contMDiff.mdifferentiable (by simp) p) rfl v
  rw [he,mfderiv_eq_fderiv] at ht
  exact ht.symm

/-- No metric-invariance premise: actual projection metric laws derive the deck pullback. -/
theorem deck_metric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (g : Γ) (p v w : Plane) :
    ThinPartCollarCylinder.metric 1 (deck Γ g p).1
      (fderiv ℝ (deck Γ g) p v) (fderiv ℝ (deck Γ g) p w) =
      ThinPartCollarCylinder.metric 1 p.1 v w := by
  letI := chartedSpace Γ h
  have ht := projection_metric Γ h ha (deck Γ g p) (fderiv ℝ (deck Γ g) p v) (fderiv ℝ (deck Γ g) p w)
  rw [projection_deck_tangent Γ h ha,projection_deck_tangent Γ h ha,projection_deck] at ht
  exact ht.symm.trans (projection_metric Γ h ha p v w)

theorem deck_density (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (g : Γ) (p : Plane) :
    Real.cosh (deck Γ g p).1*|LinearMap.det (fderiv ℝ (deck Γ g) p).toLinearMap| = Real.cosh p.1 :=
  ThinPartAmbientVolume.metric_density_change p.1 _ _ (fun v w => deck_metric Γ h ha g p v w)

/-- Global actual native deck change of variables, rather than an assumed measure law. -/
theorem deck_lintegral (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (g : Γ) (f : Plane → ℝ≥0∞) :
    (∫⁻ p, f (deck Γ g p) ∂ThinPartAmbientVolume.coordinateVolume) =
      ∫⁻ p, f p ∂ThinPartAmbientVolume.coordinateVolume := by
  let e := deck Γ g
  have hd (p : Plane) (_ : p ∈ (univ : Set Plane)) : HasFDerivWithinAt e (fderiv ℝ e p) univ p :=
    ((deck_analytic Γ ha g).differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt
  have hc := lintegral_image_eq_lintegral_abs_det_fderiv_mul ((volume : Measure ℝ).prod volume)
    MeasurableSet.univ hd e.injective.injOn (fun p => ENNReal.ofReal (Real.cosh p.1)*f p)
  have he : e '' univ = univ := by simpa only [Set.image_univ] using e.surjective.range_eq
  rw [he] at hc
  simp only [Measure.restrict_univ] at hc
  have hs := ThinPartAmbientVolume.coordinate_setLIntegral univ MeasurableSet.univ f
  have ht := ThinPartAmbientVolume.coordinate_setLIntegral univ MeasurableSet.univ (fun p => f (e p))
  simp only [Measure.restrict_univ] at hs ht
  rw [hs,ht]
  change (∫⁻ p : Plane, ENNReal.ofReal (Real.cosh p.1)*f (e p) ∂((volume : Measure ℝ).prod volume)) =
    ∫⁻ p : Plane, ENNReal.ofReal (Real.cosh p.1)*f p ∂((volume : Measure ℝ).prod volume)
  rw [hc]
  apply lintegral_congr_ae
  exact ae_of_all _ (fun p => by
    change ENNReal.ofReal (Real.cosh p.1)*f (e p) =
      ENNReal.ofReal |LinearMap.det (fderiv ℝ e p).toLinearMap| *(ENNReal.ofReal (Real.cosh (e p).1)*f (e p))
    rw [← mul_assoc,← ENNReal.ofReal_mul (abs_nonneg _),mul_comm _ (Real.cosh (e p).1),deck_density Γ h ha g p])

theorem deck_measurePreserving (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (g : Γ) :
    MeasurePreserving (deck Γ g) (weightedArea (fun p => Real.cosh p.1))
      (weightedArea (fun p => Real.cosh p.1)) := by
  have hm : ThinPartAmbientVolume.coordinateVolume = weightedArea (fun p => Real.cosh p.1) := by
    rw [ThinPartAmbientVolume.coordinateVolume_eq,← fermi_area 1]
    congr 1
    funext p
    rw [one_mul]
  rw [← hm]
  refine ⟨(deck Γ g).continuous.measurable,?_⟩
  apply Measure.ext
  intro s hs
  have ht := deck_lintegral Γ h ha g (s.indicator (fun _ => 1))
  rw [Measure.map_apply (deck Γ g).continuous.measurable hs]
  simp only [← Set.indicator_comp_right,Function.comp_def] at ht
  change (∫⁻ p, ((deck Γ g) ⁻¹' s).indicator 1 p ∂ThinPartAmbientVolume.coordinateVolume) =
    ∫⁻ p, s.indicator 1 p ∂ThinPartAmbientVolume.coordinateVolume at ht
  rw [lintegral_indicator_one ((deck Γ g).continuous.measurable hs),lintegral_indicator_one hs] at ht
  exact ht

/-- Actual native deck specialization of the proved pointwise weighted covariance. -/
theorem deck_covariance (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (g : Γ)
    (V W : Plane → Plane) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W)
    (hT : ∀ p, fderiv ℝ (deck Γ g) p (W p) = V (deck Γ g p)) (p : Plane) :
    weightedDivergence (fun p => Real.cosh p.1) W p =
      weightedDivergence (fun p => Real.cosh p.1) V (deck Γ g p) := by
  apply weighted_covariance _ _ (by fun_prop) (by fun_prop)
    (fun p => Real.cosh_pos _) (fun p => Real.cosh_pos _)
    (deck Γ g) ((deck_analytic Γ ha g).of_le (by simp))
    ?_ (deck_measurePreserving Γ h ha g) V W hV hW hT p
  rw [deck_inverse]
  exact (deck_analytic Γ ha g⁻¹).of_le (by simp)

/-- Invertibility is derived from the actual projection and Fermi differentials. -/
theorem projection_isInvertible (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (p : Plane) :
    letI := chartedSpace Γ h
    (mfderiv P P (projection Γ) p).IsInvertible := by
  letI := chartedSpace Γ h
  let L := mfderiv P P (projection Γ) p
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap (projection_tangent_bijective Γ h ha p)).toContinuousLinearEquiv,rfl⟩

/-- The actual global planar tangent pullback, with no global surface frame. -/
def testField (h : LocalDisjoint Γ) (X : Ambient Γ → Plane) (p : Plane) : Plane := by
  letI := chartedSpace Γ h
  exact VectorField.mpullback P P (projection Γ) X p

theorem testField_forward (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) (p : Plane) :
    letI := chartedSpace Γ h
    mfderiv P P (projection Γ) p (testField Γ h X p) = X (projection Γ p) := by
  letI := chartedSpace Γ h
  exact (projection_isInvertible Γ h ha p).self_apply_inverse _

theorem testField_C1 (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
      ContDiff ℝ 1 (testField Γ h X) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  have ht := hX.mpullback_vectorField (projection_analytic Γ h ha) (projection_isInvertible Γ h ha) (by simp)
  exact contMDiff_iff_contDiff.mp ((contMDiff_snd_tangentBundle_modelSpace Plane P).comp ht)

/-- Actual differentiated quotient invariance reconstructs the native deck test law. -/
theorem testField_deck (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) (g : Γ) (p : Plane) :
    fderiv ℝ (deck Γ g) p (testField Γ h X p) = testField Γ h X (deck Γ g p) := by
  letI := chartedSpace Γ h
  apply (projection_tangent_bijective Γ h ha (deck Γ g p)).1
  rw [projection_deck_tangent Γ h ha,testField_forward Γ h ha X,testField_forward Γ h ha X,projection_deck]

/-- Actual ambient quotient fibers are precisely actual planar deck orbits. -/
theorem projection_eq_iff (p u : Plane) :
    projection Γ p = projection Γ u ↔ ∃ g : Γ, deck Γ g p = u := by
  rw [projection,projection,ambientProjection_eq_iff]
  constructor
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    rw [deck_apply,hg,inverse_left 1 one_ne_zero]
  · rintro ⟨g,hg⟩
    refine ⟨g,?_⟩
    have ht := congrArg (lift 1) hg
    rw [deck_apply,inverse_right 1 one_ne_zero] at ht
    exact ht

/-- The proved covariance, not an invariant-divergence hypothesis, separates actual quotient fibers. -/
theorem divergence_fibers (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    ∀ p u, projection Γ p = projection Γ u →
      weightedDivergence (fun p => Real.cosh p.1) (testField Γ h X) p =
        weightedDivergence (fun p => Real.cosh p.1) (testField Γ h X) u := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX p u he
  obtain ⟨g,rfl⟩ := (projection_eq_iff Γ p u).mp he
  exact deck_covariance Γ h ha g _ _ (testField_C1 Γ h ha X hX) (testField_C1 Γ h ha X hX)
    (testField_deck Γ h ha X g) p

/-- The descended Gram-density divergence; independence of the chosen lift is proved below. -/
def divergence (h : LocalDisjoint Γ) (X : Ambient Γ → Plane) (q : Ambient Γ) : ℝ :=
  weightedDivergence (fun p => Real.cosh p.1) (testField Γ h X) (inverse 1 q.out)

theorem divergence_projection (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    ∀ p, divergence Γ h X (projection Γ p) =
      weightedDivergence (fun p => Real.cosh p.1) (testField Γ h X) p := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX p
  apply divergence_fibers Γ h ha X hX
  change ambientProjection Γ (lift 1 (inverse 1 (projection Γ p).out)) = projection Γ p
  rw [inverse_right 1 one_ne_zero]
  exact Quotient.out_eq _

/-- Every actual ambient chart uses the same literal derivative-defined density divergence. -/
theorem divergence_chart (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    ∀ z p, divergence Γ h X ((localChart Γ h z).symm p) =
      weightedDivergence (fun p => Real.cosh p.1)
        (VectorField.mpullback P P (localChart Γ h z).symm X) p := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX z p
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
  rw [he]
  exact divergence_projection Γ h ha X hX p

variable (ell : ℝ) [NeZero ell]

/-- The two actual global parametrizations agree through the native Fermi scale. -/
theorem projection_scale (hΓ : periodGroup ell ≤ Γ) (p : Plane) :
    projection Γ (fermiScale ell (NeZero.ne ell) p) =
      ambientMap ell Γ hΓ (ThinPartFermiTangent.parameter ell p) := by
  change ambientProjection Γ (lift 1 (inverse 1 (lift ell p))) = _
  rw [inverse_right 1 one_ne_zero]
  rfl

/-- Actual lifted components of the actual cylinder test. -/
def cylinderField (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ) (X : Ambient Γ → Plane) (p : Plane) : Plane :=
  ThinPartFermiWeakTests.components ell (ThinPartCollarTangent.pullback ell Γ h hΓ X)
    (ThinPartFermiTangent.parameter ell p)

theorem cylinderField_C1 (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
      ContDiff ℝ 1 (cylinderField Γ ell h hΓ X) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  exact contMDiff_iff_contDiff.mp
    ((ThinPartCollarTangent.pullback_components_C1 ell Γ h ha hΓ X hX).comp
      ((ThinPartFermiTangent.parameter_analytic ell).of_le (by simp)))

/-- The actual rescaled cylinder field satisfies the literal forward derivative law. -/
theorem cylinderField_forward (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (X : Ambient Γ → Plane) (p : Plane) :
    fderiv ℝ (fermiScale ell (NeZero.ne ell)) p (cylinderField Γ ell h hΓ X p) =
      testField Γ h X (fermiScale ell (NeZero.ne ell) p) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let Y := ThinPartCollarTangent.pullback ell Γ h hΓ X
  have hv : mfderiv P P (ThinPartFermiTangent.parameter ell) p (cylinderField Γ ell h hΓ X p) =
      Y (ThinPartFermiTangent.parameter ell p) := by
    apply (ThinPartFermiTangent.globalCoordinates ell _).injective
    rw [ThinPartFermiTangent.parameter_differential]
    rfl
  have he : projection Γ ∘ fermiScale ell (NeZero.ne ell) =
      ambientMap ell Γ hΓ ∘ ThinPartFermiTangent.parameter ell := funext (projection_scale Γ ell hΓ)
  have hleft := mfderiv_comp_apply_of_eq p
    ((projection_analytic Γ h ha).mdifferentiable (by simp) _)
    ((fermiScale_C1 ell (NeZero.ne ell)).contMDiff.mdifferentiable (by simp) p) rfl
    (cylinderField Γ ell h hΓ X p)
  have hright := mfderiv_comp_apply_of_eq p
    ((ambientMap_analytic Γ h ha ell hΓ).mdifferentiable (by simp) _)
    ((ThinPartFermiTangent.parameter_analytic ell).mdifferentiable (by simp) p) rfl
    (cylinderField Γ ell h hΓ X p)
  rw [he] at hleft
  rw [hright,hv,ThinPartCollarTangent.pullback_forward ell Γ h ha hΓ X] at hleft
  rw [mfderiv_eq_fderiv] at hleft
  apply (projection_tangent_bijective Γ h ha _).1
  rw [testField_forward Γ h ha X]
  exact hleft.symm.trans (congrArg X (projection_scale Γ ell hΓ p).symm)

/-- Intrinsic ambient divergence equals the existing cylinder divergence of the actual test pullback. -/
theorem divergence_cylinder (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    ∀ q, divergence Γ h X (ambientMap ell Γ hΓ q) =
      ThinPartFermiWeakTests.divergence ell (ThinPartCollarTangent.pullback ell Γ h hΓ X) q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX q
  obtain ⟨z,rfl⟩ := (ThinPartFermiQuotient.quotientMap_openQuotient ell (NeZero.ne ell)).surjective q
  obtain ⟨p,rfl⟩ := (homeomorph ell (NeZero.ne ell)).surjective z
  change divergence Γ h X (ambientMap ell Γ hΓ (ThinPartFermiTangent.parameter ell p)) = _
  rw [← projection_scale Γ ell hΓ p,divergence_projection Γ h ha X hX]
  have ht := weighted_covariance _ _ (by fun_prop) (by fun_prop)
    (fun p => mul_pos hell (Real.cosh_pos _)) (fun p => Real.cosh_pos _)
    (fermiScale ell (ne_of_gt hell)) (fermiScale_C1 ell _) (fermiScale_inverse_C1 ell _)
    (fermiScale_measurePreserving ell hell) (testField Γ h X) (cylinderField Γ ell h hΓ X)
    (testField_C1 Γ h ha X hX) (cylinderField_C1 Γ ell h ha hΓ X hX)
    (cylinderField_forward Γ ell h ha hΓ X) p
  exact ht.symm.trans (cylinder_divergence ell _ (ThinPartCollarTangent.pullback_C1 ell Γ h ha hΓ X hX) p)

/-- Actual ambient-divergence weak identity, with its integration domain explicitly the cylinder. -/
theorem weak_divergence_pairing (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (w : ℝ) (hw : 0 < w) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    (∫ q, ThinPartFermiQuotient.trial ell (NeZero.ne ell) w q*divergence Γ h X (ambientMap ell Γ hΓ q)
      ∂ThinPartFermiMetricVolume.metricVolume ell) =
    -(∫ q, ThinPartAmbientMetric.metricMap Γ h ha (ambientMap ell Γ hΓ q)
      (mfderiv P P (ambientMap ell Γ hΓ) q (ThinPartFermiTangent.trialGradient ell w q))
      (X (ambientMap ell Γ hΓ q)) ∂ThinPartFermiMetricVolume.metricVolume ell) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  simp_rw [divergence_cylinder Γ ell hell h ha hΓ X hX]
  exact ThinPartCollarTangent.weak_pullback_pairing ell Γ hell h ha hΓ w hw X hX

/-- The actual ambient-divergence trial term is genuinely integrable on the cylinder. -/
theorem divergence_product_integrable (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (w : ℝ) (X : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,X q⟩ : TangentBundle P (Ambient Γ))) →
    Integrable (fun q => ThinPartFermiQuotient.trial ell (NeZero.ne ell) w q*
      divergence Γ h X (ambientMap ell Γ hΓ q)) (ThinPartFermiMetricVolume.metricVolume ell) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  intro hX
  simp_rw [divergence_cylinder Γ ell hell h ha hΓ X hX]
  exact ThinPartCollarTangent.pullback_trial_product_integrable ell Γ hell h ha hΓ w X hX

/-- The genuine cyclic unit radial test has the actual nonconstant Fermi divergence. -/
theorem genuine_cyclic_divergence (hell : 0 < ell) (p : Plane) :
    divergence (periodGroup ell) (cyclic_localDisjoint ell) (ThinPartCollarTangent.cyclicTest ell)
      (ambientProjection (periodGroup ell) (lift ell p)) = Real.tanh p.1 := by
  have ht := divergence_cylinder (periodGroup ell) ell hell (cyclic_localDisjoint ell)
    (cyclic_analytic ell) le_rfl (ThinPartCollarTangent.cyclicTest ell)
    (ThinPartCollarTangent.cyclicTest_C1 ell) (ThinPartFermiTangent.parameter ell p)
  have hY : ThinPartCollarTangent.pullback ell (periodGroup ell) (cyclic_localDisjoint ell) le_rfl
      (ThinPartCollarTangent.cyclicTest ell) = ThinPartFermiTangent.radialFrame ell :=
    funext (ThinPartCollarTangent.cyclicTest_pullback ell)
  rw [hY] at ht
  have hc := cylinder_divergence ell (ThinPartFermiTangent.radialFrame ell)
    (ThinPartFermiWeakTests.radialFrame_C1 ell) p
  have he : (fun z => ThinPartFermiWeakTests.components ell (ThinPartFermiTangent.radialFrame ell)
      (ThinPartFermiTangent.parameter ell z)) = fun _ : Plane => (1,0) := by
    funext z
    exact (ThinPartFermiTangent.globalCoordinates ell _).apply_symm_apply _
  rw [he,genuine_fermi_radial ell (NeZero.ne ell)] at hc
  exact ht.trans hc.symm

end Bolza.ThinPartAmbientDivergence
