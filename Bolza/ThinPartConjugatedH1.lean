/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartConjugatedTests

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartConjugatedH1
open Topology Set MeasureTheory Filter Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartConjugatedAction
open ThinPartUniformizingAction ThinPartConjugatedGeometry ThinPartConjugatedTests
local notation "P" => 𝓘(ℝ,Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (p : SL(2,ℝ))
local notation "Γp" => conjugated Γ (nativeSL2 p)
local notation "F" => quotientHomeomorph Γ (nativeSL2 p)
local notation "hp" => localDisjoint Γ (nativeSL2 p)

/-- The inverse of the checked actual full-volume conjugation is measure preserving. -/
theorem backward_measurePreserving (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    MeasurePreserving (F).symm (ThinPartAmbientVolume.metricVolume Γ h)
      (ThinPartAmbientVolume.metricVolume Γp (hp h)) := by
  have hm := forward_measurePreserving Γ p h ha
  refine ⟨(F).symm.continuous.measurable, ?_⟩
  rw [← hm.map_eq,Measure.map_map (F).symm.continuous.measurable hm.measurable]
  have he : (F).symm ∘ F = id := funext (F).symm_apply_apply
  rw [he,Measure.map_id]

theorem backward_integral (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (f : Ambient Γp → ℝ) (hf : AEStronglyMeasurable f (ThinPartAmbientVolume.metricVolume Γp (hp h))) :
    (∫ y, f ((F).symm y) ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, f q ∂ThinPartAmbientVolume.metricVolume Γp (hp h) := by
  have hm := backward_measurePreserving Γ p h ha
  rw [← hm.map_eq] at hf ⊢
  exact (integral_map hm.aemeasurable hf).symm

theorem backward_integrable_iff (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (f : Ambient Γp → ℝ) (hf : AEStronglyMeasurable f (ThinPartAmbientVolume.metricVolume Γp (hp h))) :
    Integrable (fun y => f ((F).symm y)) (ThinPartAmbientVolume.metricVolume Γ h) ↔
      Integrable f (ThinPartAmbientVolume.metricVolume Γp (hp h)) :=
  (backward_measurePreserving Γ p h ha).integrable_comp hf

/-- The literal pushforward field is the forward differential at the inverse point. -/

theorem pushforward_formula (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (V : Ambient Γp → Plane) (y : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    pushforward Γ p h V y = mfderiv P P F ((F).symm y) (V ((F).symm y)) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  have hh := pullback_forward Γ p h ha (pushforward Γ p h V) ((F).symm y)
  rw [pullback_pushforward Γ p h ha,Homeomorph.apply_symm_apply] at hh
  exact hh.symm

theorem pushforward_measurable (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (V : Ambient Γp → Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    @Measurable (Ambient Γp) (TangentBundle P (Ambient Γp)) inferInstance (borel _)
      (fun q => (⟨q,V q⟩ : TangentBundle P (Ambient Γp))) →
    @Measurable (Ambient Γ) (TangentBundle P (Ambient Γ)) inferInstance (borel _)
      (fun y => (⟨y,pushforward Γ p h V y⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : MeasurableSpace (TangentBundle P (Ambient Γ)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γ)) := ⟨rfl⟩
  letI : MeasurableSpace (TangentBundle P (Ambient Γp)) := borel _
  letI : BorelSpace (TangentBundle P (Ambient Γp)) := ⟨rfl⟩
  intro hV
  have hm := ((forward_analytic Γ p h ha).continuous_tangentMap (by simp)).measurable.comp
    (hV.comp (F).symm.continuous.measurable)
  have he : (fun y => (⟨y,pushforward Γ p h V y⟩ : TangentBundle P (Ambient Γ))) =
      fun y => tangentMap P P F (⟨(F).symm y,V ((F).symm y)⟩ : TangentBundle P (Ambient Γp)) := by
    funext y
    change (⟨y,pushforward Γ p h V y⟩ : TangentBundle P (Ambient Γ)) =
      ⟨F ((F).symm y),mfderiv P P F ((F).symm y) (V ((F).symm y))⟩
    rw [Homeomorph.apply_symm_apply,pushforward_formula Γ p h ha]
    rfl
  rw [he]
  exact hm

open scoped Bundle in
theorem pushforward_inner (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (V X : Ambient Γp → Plane) (y : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    @inner ℝ (TangentSpace P y) _ (pushforward Γ p h V y) (pushforward Γ p h X y) =
      @inner ℝ (TangentSpace P ((F).symm y)) _ (V ((F).symm y)) (X ((F).symm y)) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  have hh := pullback_inner Γ p h ha (pushforward Γ p h V) (pushforward Γ p h X) ((F).symm y)
  rw [pullback_pushforward Γ p h ha,pullback_pushforward Γ p h ha,Homeomorph.apply_symm_apply] at hh
  exact hh.symm

open scoped Bundle in
theorem pushforward_norm (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (V : Ambient Γp → Plane) (y : Ambient Γ) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    @norm (TangentSpace P y) _ (pushforward Γ p h V y) =
      @norm (TangentSpace P ((F).symm y)) _ (V ((F).symm y)) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  have hh := pullback_norm Γ p h ha (pushforward Γ p h V) ((F).symm y)
  rw [pullback_pushforward Γ p h ha,Homeomorph.apply_symm_apply] at hh
  exact hh.symm

open scoped Bundle in
theorem pushforward_energy (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (V : Ambient Γp → Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    Integrable (fun q => @norm (TangentSpace P q) _ (V q)^2) (ThinPartAmbientVolume.metricVolume Γp (hp h)) →
    Integrable (fun y => @norm (TangentSpace P y) _ (pushforward Γ p h V y)^2) (ThinPartAmbientVolume.metricVolume Γ h) ∧
    (∫ y, @norm (TangentSpace P y) _ (pushforward Γ p h V y)^2 ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, @norm (TangentSpace P q) _ (V q)^2 ∂ThinPartAmbientVolume.metricVolume Γp (hp h) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  intro hE
  have he : (fun y => @norm (TangentSpace P y) _ (pushforward Γ p h V y)^2) =
      fun y => @norm (TangentSpace P ((F).symm y)) _ (V ((F).symm y))^2 := by
    funext y
    rw [pushforward_norm Γ p h ha]
  rw [he]
  exact ⟨(backward_integrable_iff Γ p h ha _ hE.aestronglyMeasurable).mpr hE,
    backward_integral Γ p h ha _ hE.aestronglyMeasurable⟩

/-- Identify the previously admitted literal L2 pullback with the library linear isometry. -/
theorem scalarPull_eq (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (u : ThinPartAmbientWeakGraph.Scalar Γ h) :
    scalarPull Γ p h ha u = Lp.compMeasurePreserving F (forward_measurePreserving Γ p h ha) u := by
  apply Lp.ext
  filter_upwards [scalarPull_ae Γ p h ha u, Lp.coeFn_compMeasurePreserving u (forward_measurePreserving Γ p h ha)] with q hq hr
  exact hq.trans hr.symm

/-- The inverse scalar map uses the actual inverse volume law. -/
def scalarPush (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (u : ThinPartAmbientWeakGraph.Scalar Γp (hp h)) : ThinPartAmbientWeakGraph.Scalar Γ h :=
  Lp.compMeasurePreserving (F).symm (backward_measurePreserving Γ p h ha) u

theorem scalarPush_ae (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (u : ThinPartAmbientWeakGraph.Scalar Γp (hp h)) :
    ∀ᵐ y ∂ThinPartAmbientVolume.metricVolume Γ h, scalarPush Γ p h ha u y = u ((F).symm y) :=
  Lp.coeFn_compMeasurePreserving u (backward_measurePreserving Γ p h ha)

theorem scalarPush_pull (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (u : ThinPartAmbientWeakGraph.Scalar Γ h) : scalarPush Γ p h ha (scalarPull Γ p h ha u) = u := by
  apply Lp.ext
  filter_upwards [scalarPush_ae Γ p h ha (scalarPull Γ p h ha u),
    (backward_measurePreserving Γ p h ha).quasiMeasurePreserving.ae (scalarPull_ae Γ p h ha u)] with y hy hz
  rw [hy,hz,Homeomorph.apply_symm_apply]

theorem scalarPull_push (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (u : ThinPartAmbientWeakGraph.Scalar Γp (hp h)) : scalarPull Γ p h ha (scalarPush Γ p h ha u) = u := by
  apply Lp.ext
  filter_upwards [scalarPull_ae Γ p h ha (scalarPush Γ p h ha u),
    (forward_measurePreserving Γ p h ha).quasiMeasurePreserving.ae (scalarPush_ae Γ p h ha u)] with q hq hz
  rw [hq,hz,Homeomorph.symm_apply_apply]

/-- Actual scalar L2 conjugation, including inverse and norm, independently of any weak-domain claim. -/
def scalarL2Equiv (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    ThinPartAmbientWeakGraph.Scalar Γ h ≃ₗᵢ[ℝ] ThinPartAmbientWeakGraph.Scalar Γp (hp h) := by
  let L := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ F (forward_measurePreserving Γ p h ha)
  refine { toLinearEquiv := { L.toLinearMap with
    toFun := scalarPull Γ p h ha
    invFun := scalarPush Γ p h ha
    left_inv := scalarPush_pull Γ p h ha
    right_inv := scalarPull_push Γ p h ha
    map_add' := ?_
    map_smul' := ?_ }, norm_map' := ?_ }
  · intro u v
    simp only [scalarPull_eq]
    exact map_add L u v
  · intro r u
    simp only [scalarPull_eq]
    exact map_smul L r u
  · intro u
    change ‖scalarPull Γ p h ha u‖ = ‖u‖
    rw [scalarPull_eq]
    exact L.norm_map u

open scoped Bundle in
theorem weak_push (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (u : ThinPartAmbientWeakGraph.Scalar Γp (hp h)) (V : Ambient Γp → Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    (∀ Y : ThinPartAmbientWeakTests.TestField Γp (hp h) (analyticAction Γ p ha),
      Integrable (fun q => u q*ThinPartAmbientDivergence.divergence Γp (hp h) Y.field q) (ThinPartAmbientVolume.metricVolume Γp (hp h)) ∧
      Integrable (fun q => @inner ℝ (TangentSpace P q) _ (V q) (Y.field q)) (ThinPartAmbientVolume.metricVolume Γp (hp h)) ∧
      (∫ q, u q*ThinPartAmbientDivergence.divergence Γp (hp h) Y.field q ∂ThinPartAmbientVolume.metricVolume Γp (hp h)) =
        -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (Y.field q) ∂ThinPartAmbientVolume.metricVolume Γp (hp h))) →
    ∀ X : ThinPartAmbientWeakTests.TestField Γ h ha,
      Integrable (fun y => scalarPush Γ p h ha u y*ThinPartAmbientDivergence.divergence Γ h X.field y) (ThinPartAmbientVolume.metricVolume Γ h) ∧
      Integrable (fun y => @inner ℝ (TangentSpace P y) _ (pushforward Γ p h V y) (X.field y)) (ThinPartAmbientVolume.metricVolume Γ h) ∧
      (∫ y, scalarPush Γ p h ha u y*ThinPartAmbientDivergence.divergence Γ h X.field y ∂ThinPartAmbientVolume.metricVolume Γ h) =
        -(∫ y, @inner ℝ (TangentSpace P y) _ (pushforward Γ p h V y) (X.field y) ∂ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  intro hw X
  let Y := pullbackTest Γ p h ha X
  have hI := (hw Y).1
  have hJ := (hw Y).2.1
  have hd (y : Ambient Γ) : ThinPartAmbientDivergence.divergence Γp (hp h) Y.field ((F).symm y) =
      ThinPartAmbientDivergence.divergence Γ h X.field y := by
    have hh := divergence_pullback Γ p h ha X.field X.regular ((F).symm y)
    rw [Homeomorph.apply_symm_apply] at hh
    exact hh
  have hev : (fun y => scalarPush Γ p h ha u y*ThinPartAmbientDivergence.divergence Γ h X.field y) =ᵐ[
      ThinPartAmbientVolume.metricVolume Γ h]
      (fun y => u ((F).symm y)*ThinPartAmbientDivergence.divergence Γp (hp h) Y.field ((F).symm y)) := by
    filter_upwards [scalarPush_ae Γ p h ha u] with y hy
    rw [hy,hd]
  have hei : (fun y => @inner ℝ (TangentSpace P y) _ (pushforward Γ p h V y) (X.field y)) =
      (fun y => @inner ℝ (TangentSpace P ((F).symm y)) _ (V ((F).symm y)) (Y.field ((F).symm y))) := by
    funext y
    have hXy := congrFun (pushforward_pullback Γ p h ha X.field) y
    change pushforward Γ p h Y.field y = X.field y at hXy
    calc
      _ = @inner ℝ (TangentSpace P y) _ (pushforward Γ p h V y) (pushforward Γ p h Y.field y) := by rw [hXy]
      _ = _ := pushforward_inner Γ p h ha V Y.field y
  refine ⟨((backward_integrable_iff Γ p h ha _ hI.aestronglyMeasurable).mpr hI).congr hev.symm,?_,?_⟩
  · rw [hei]
    exact (backward_integrable_iff Γ p h ha _ hJ.aestronglyMeasurable).mpr hJ
  · calc
      _ = ∫ y, u ((F).symm y)*ThinPartAmbientDivergence.divergence Γp (hp h) Y.field ((F).symm y)
          ∂ThinPartAmbientVolume.metricVolume Γ h := integral_congr_ae hev
      _ = ∫ q, u q*ThinPartAmbientDivergence.divergence Γp (hp h) Y.field q
          ∂ThinPartAmbientVolume.metricVolume Γp (hp h) := backward_integral Γ p h ha _ hI.aestronglyMeasurable
      _ = -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (Y.field q)
          ∂ThinPartAmbientVolume.metricVolume Γp (hp h)) := (hw Y).2.2
      _ = -(∫ y, @inner ℝ (TangentSpace P ((F).symm y)) _ (V ((F).symm y)) (Y.field ((F).symm y))
          ∂ThinPartAmbientVolume.metricVolume Γ h) :=
        congrArg Neg.neg (backward_integral Γ p h ha _ hJ.aestronglyMeasurable).symm
      _ = _ := by rw [hei]

/-- Reverse admission derives all compact-test identities and both integrability terms. -/
theorem valueDomain_push (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h))
    (u : ThinPartAmbientWeakGraph.Scalar Γp (hp h))
    (hu : u ∈ ThinPartAmbientWeakGraph.valueDomain B (analyticAction Γ p ha)) :
    scalarPush Γ p h ha u ∈ ThinPartAmbientWeakGraph.valueDomain A ha := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  obtain ⟨V,hV,hE,hw⟩ := (ThinPartAmbientWeakGraph.valueDomain_iff_manifold B (analyticAction Γ p ha) u).mp hu
  exact (ThinPartAmbientWeakGraph.valueDomain_iff_manifold A ha _).mpr
    ⟨pushforward Γ p h V,pushforward_measurable Γ p h ha V hV,(pushforward_energy Γ p h ha V hE).1,
      weak_push Γ p h ha u V hw⟩


open ThinPartAmbientScalarH1

/-- The scalar H1 type synonym retains its faithful actual L2 value map. -/
theorem value_injective (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (A : ThinPartAmbientL2.Cover Γ h) :
    Function.Injective (value A ha) := by
  change Function.Injective (fun u : ↥(ThinPartAmbientWeakGraph.valueDomain A ha) => u.val)
  exact Subtype.val_injective

def h1Pull (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h))
    (u : ScalarH1 A ha) : ScalarH1 B (analyticAction Γ p ha) :=
  ⟨scalarPull Γ p h ha (value A ha u),
    valueDomain_pull Γ p h ha A B _ (show ThinPartAmbientWeakGraph.valueDomain A ha from u).property⟩

def h1Push (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h))
    (u : ScalarH1 B (analyticAction Γ p ha)) : ScalarH1 A ha :=
  ⟨scalarPush Γ p h ha (value B (analyticAction Γ p ha) u),
    valueDomain_push Γ p h ha A B _ (show ThinPartAmbientWeakGraph.valueDomain B (analyticAction Γ p ha) from u).property⟩

/-- Complete scalar domains are algebraically equivalent for arbitrary actual Borel covers. -/
def h1LinearEquiv (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h)) :
    ScalarH1 A ha ≃ₗ[ℝ] ScalarH1 B (analyticAction Γ p ha) where
  toFun := h1Pull Γ p h ha A B
  invFun := h1Push Γ p h ha A B
  left_inv u := by
    apply value_injective Γ h ha A
    exact scalarPush_pull Γ p h ha (value A ha u)
  right_inv u := by
    apply value_injective Γp (hp h) (analyticAction Γ p ha) B
    exact scalarPull_push Γ p h ha (value B (analyticAction Γ p ha) u)
  map_add' u v := by
    apply value_injective Γp (hp h) (analyticAction Γ p ha) B
    exact (scalarL2Equiv Γ p h ha).map_add (value A ha u) (value A ha v)
  map_smul' r u := by
    apply value_injective Γp (hp h) (analyticAction Γ p ha) B
    exact (scalarL2Equiv Γ p h ha).map_smul r (value A ha u)

open scoped Bundle in
/-- The selected gradient of reverse transport equals the actual pushed geometric field a.e. -/
theorem h1Push_gradient (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h))
    (u : ScalarH1 B (analyticAction Γ p ha)) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    ∀ᵐ y ∂ThinPartAmbientVolume.metricVolume Γ h,
      gradient A ha (h1Push Γ p h ha A B u) y =
        pushforward Γ p h (gradient B (analyticAction Γ p ha) u) y := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  let s := (scalarH1Equiv B (analyticAction Γ p ha)).symm u
  have hV := ThinPartAmbientWeakGraph.gradient_measurable B (analyticAction Γ p ha) (s : ThinPartAmbientWeakGraph.State Γp (hp h))
  have hE := (ThinPartAmbientWeakGraph.gradient_energy B (analyticAction Γ p ha) (s : ThinPartAmbientWeakGraph.State Γp (hp h))).1
  have hw : ∀ Y : ThinPartAmbientWeakTests.TestField Γp (hp h) (analyticAction Γ p ha),
      Integrable (fun q => value B (analyticAction Γ p ha) u q*ThinPartAmbientDivergence.divergence Γp (hp h) Y.field q) (ThinPartAmbientVolume.metricVolume Γp (hp h)) ∧
      Integrable (fun q => @inner ℝ (TangentSpace P q) _ (gradient B (analyticAction Γ p ha) u q) (Y.field q)) (ThinPartAmbientVolume.metricVolume Γp (hp h)) ∧
      (∫ q, value B (analyticAction Γ p ha) u q*ThinPartAmbientDivergence.divergence Γp (hp h) Y.field q ∂ThinPartAmbientVolume.metricVolume Γp (hp h)) =
        -(∫ q, @inner ℝ (TangentSpace P q) _ (gradient B (analyticAction Γ p ha) u q) (Y.field q) ∂ThinPartAmbientVolume.metricVolume Γp (hp h)) := by
    intro Y
    have hv := value_graph B (analyticAction Γ p ha) u
    change (s : ThinPartAmbientWeakGraph.State Γp (hp h)) 0 = value B (analyticAction Γ p ha) u at hv
    rw [← hv]
    exact ⟨ThinPartAmbientWeakGraph.value_product_integrable (analyticAction Γ p ha) (s : ThinPartAmbientWeakGraph.State Γp (hp h)) Y,
      ThinPartAmbientWeakGraph.pairing_integrable B (analyticAction Γ p ha) (s : ThinPartAmbientWeakGraph.State Γp (hp h)) Y,
      (ThinPartAmbientWeakGraph.weakGraph_iff_manifold B (analyticAction Γ p ha) _).mp s.property Y⟩
  exact field_unique A ha (h1Push Γ p h ha A B u) _
    (pushforward_measurable Γ p h ha _ hV) (pushforward_energy Γ p h ha _ hE).1
    (fun X => (weak_push Γ p h ha _ _ hw X).2.2)

open scoped Bundle in
/-- Forward selected gradients agree with the actual inverse-differential pullback a.e. -/
theorem h1Pull_gradient (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h))
    (u : ScalarH1 A ha) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γp (hp h),
      gradient B (analyticAction Γ p ha) (h1Pull Γ p h ha A B u) q = pullback Γ p h (gradient A ha u) q := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  have hg := (forward_measurePreserving Γ p h ha).quasiMeasurePreserving.ae
    (h1Push_gradient Γ p h ha A B (h1Pull Γ p h ha A B u))
  have he := (h1LinearEquiv Γ p h ha A B).symm_apply_apply u
  change h1Push Γ p h ha A B (h1Pull Γ p h ha A B u) = u at he
  rw [he] at hg
  filter_upwards [hg] with q hq
  have hh := congrArg (fun v : Plane => (mfderiv P P F q).inverse v) hq
  change pullback Γ p h (gradient A ha u) q =
    pullback Γ p h (pushforward Γ p h (gradient B (analyticAction Γ p ha) (h1Pull Γ p h ha A B u))) q at hh
  rw [pullback_pushforward Γ p h ha] at hh
  exact hh.symm

/-- Reverse transport preserves the actual complete graph norm, rather than only its L2 part. -/
theorem h1Push_norm (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h))
    (u : ScalarH1 B (analyticAction Γ p ha)) :
    letI := scalarNormedGroup A ha
    letI := scalarNormedGroup B (analyticAction Γ p ha)
    ‖h1Push Γ p h ha A B u‖ = ‖u‖ := by
  letI := scalarNormedGroup A ha
  letI := scalarNormedGroup B (analyticAction Γ p ha)
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [scalar_norm_energy A ha,scalar_norm_energy B (analyticAction Γ p ha)]
  have hv : ‖value A ha (h1Push Γ p h ha A B u)‖ = ‖value B (analyticAction Γ p ha) u‖ :=
    Lp.norm_compMeasurePreserving _ (backward_measurePreserving Γ p h ha)
  have hE := (ThinPartAmbientWeakGraph.gradient_energy B (analyticAction Γ p ha)
    ((scalarH1Equiv B (analyticAction Γ p ha)).symm u : ThinPartAmbientWeakGraph.State Γp (hp h))).1
  have he : (∫ y, @norm (TangentSpace P y) _ (gradient A ha (h1Push Γ p h ha A B u) y)^2 ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, @norm (TangentSpace P q) _ (gradient B (analyticAction Γ p ha) u q)^2 ∂ThinPartAmbientVolume.metricVolume Γp (hp h) := by
    calc
      _ = ∫ y, @norm (TangentSpace P y) _ (pushforward Γ p h (gradient B (analyticAction Γ p ha) u) y)^2
          ∂ThinPartAmbientVolume.metricVolume Γ h := by
        apply integral_congr_ae
        filter_upwards [h1Push_gradient Γ p h ha A B u] with y hy
        rw [hy]
      _ = _ := (pushforward_energy Γ p h ha _ hE).2
  change ‖value A ha (h1Push Γ p h ha A B u)‖^2 +
    (∫ y, @norm (TangentSpace P y) _ (gradient A ha (h1Push Γ p h ha A B u) y)^2 ∂ThinPartAmbientVolume.metricVolume Γ h) =
    ‖value B (analyticAction Γ p ha) u‖^2 +
    (∫ q, @norm (TangentSpace P q) _ (gradient B (analyticAction Γ p ha) u q)^2 ∂ThinPartAmbientVolume.metricVolume Γp (hp h))
  rw [hv,he]

/-- Conjugation identifies complete intrinsic scalar H1 domains with their mass-plus-energy norms. -/
def h1Isometry (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h)) :
    letI := scalarNormedGroup A ha
    letI := scalarNormedSpace A ha
    letI := scalarNormedGroup B (analyticAction Γ p ha)
    letI := scalarNormedSpace B (analyticAction Γ p ha)
    ScalarH1 A ha ≃ₗᵢ[ℝ] ScalarH1 B (analyticAction Γ p ha) := by
  letI := scalarNormedGroup A ha
  letI := scalarNormedSpace A ha
  letI := scalarNormedGroup B (analyticAction Γ p ha)
  letI := scalarNormedSpace B (analyticAction Γ p ha)
  refine { h1LinearEquiv Γ p h ha A B with norm_map' := ?_ }
  intro u
  have hh := h1Push_norm Γ p h ha A B (h1Pull Γ p h ha A B u)
  have he := (h1LinearEquiv Γ p h ha A B).symm_apply_apply u
  change h1Push Γ p h ha A B (h1Pull Γ p h ha A B u) = u at he
  rw [he] at hh
  exact hh.symm

/-- Scalar mass is preserved in the inherited L2 carrier as well as in H1. -/
theorem h1Pull_mass (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h))
    (u : ScalarH1 A ha) :
    ‖value B (analyticAction Γ p ha) (h1Pull Γ p h ha A B u)‖ = ‖value A ha u‖ :=
  (scalarL2Equiv Γ p h ha).norm_map (value A ha u)

/-- Actual scalar integrals, hence the integral-zero condition, transport on the complete domain. -/
theorem h1Pull_integral (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h))
    (u : ScalarH1 A ha) :
    (∫ q, value B (analyticAction Γ p ha) (h1Pull Γ p h ha A B u) q ∂ThinPartAmbientVolume.metricVolume Γp (hp h)) =
      ∫ y, value A ha u y ∂ThinPartAmbientVolume.metricVolume Γ h := by
  calc
    _ = ∫ q, value A ha u (F q) ∂ThinPartAmbientVolume.metricVolume Γp (hp h) :=
      integral_congr_ae (scalarPull_ae Γ p h ha (value A ha u))
    _ = _ := forward_integral Γ p h ha _ (Lp.aestronglyMeasurable _)

open scoped Bundle in
/-- Exact installed selected-gradient energy transports on the complete H1 carrier. -/
theorem h1Pull_energy (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h))
    (u : ScalarH1 A ha) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    (∫ q, @norm (TangentSpace P q) _ (gradient B (analyticAction Γ p ha) (h1Pull Γ p h ha A B u) q)^2
      ∂ThinPartAmbientVolume.metricVolume Γp (hp h)) =
    ∫ y, @norm (TangentSpace P y) _ (gradient A ha u y)^2 ∂ThinPartAmbientVolume.metricVolume Γ h := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  have hE := (ThinPartAmbientWeakGraph.gradient_energy A ha
    ((scalarH1Equiv A ha).symm u : ThinPartAmbientWeakGraph.State Γ h)).1
  calc
    _ = ∫ q, @norm (TangentSpace P q) _ (pullback Γ p h (gradient A ha u) q)^2
        ∂ThinPartAmbientVolume.metricVolume Γp (hp h) := by
      apply integral_congr_ae
      filter_upwards [h1Pull_gradient Γ p h ha A B u] with q hq
      rw [hq]
    _ = _ := (pullback_energy Γ p h ha _ hE).2

open scoped Bundle in
/-- The quantified all-H1 variational input is equivalent under actual conjugation.
This transports an input; it does not construct the physical first eigenvalue. -/
theorem variational_iff (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (A : ThinPartAmbientL2.Cover Γ h) (B : ThinPartAmbientL2.Cover Γp (hp h)) (lambda : ℝ) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (hp h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
    (∀ u : ScalarH1 A ha,
      (∫ y, value A ha u y ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 →
      lambda*‖value A ha u‖^2 ≤ ∫ y, @norm (TangentSpace P y) _ (gradient A ha u y)^2 ∂ThinPartAmbientVolume.metricVolume Γ h) ↔
    (∀ v : ScalarH1 B (analyticAction Γ p ha),
      (∫ q, value B (analyticAction Γ p ha) v q ∂ThinPartAmbientVolume.metricVolume Γp (hp h)) = 0 →
      lambda*‖value B (analyticAction Γ p ha) v‖^2 ≤
        ∫ q, @norm (TangentSpace P q) _ (gradient B (analyticAction Γ p ha) v q)^2 ∂ThinPartAmbientVolume.metricVolume Γp (hp h)) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (hp h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (hp h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) := ThinPartAmbientMetric.bundle Γp (hp h) (analyticAction Γ p ha)
  constructor
  · intro hv v hm
    let u := h1Push Γ p h ha A B v
    have he := (h1LinearEquiv Γ p h ha A B).apply_symm_apply v
    change h1Pull Γ p h ha A B u = v at he
    have hm' : (∫ y, value A ha u y ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
      rw [← h1Pull_integral Γ p h ha A B u,he]
      exact hm
    have hh := hv u hm'
    have hmass := h1Pull_mass Γ p h ha A B u
    have henergy := h1Pull_energy Γ p h ha A B u
    rw [he] at hmass henergy
    rwa [← hmass,← henergy] at hh
  · intro hv u hm
    have hm' := (h1Pull_integral Γ p h ha A B u).trans hm
    have hh := hv (h1Pull Γ p h ha A B u) hm'
    rwa [h1Pull_mass Γ p h ha A B u,h1Pull_energy Γ p h ha A B u] at hh

/-- A genuine nonzero cyclic H1 value transports to the nondiagonal conjugate with mass one. -/
theorem genuine_cyclic_h1 :
    let Γ := periodGroup 1
    let p := ThinPartHyperbolicNormalForm.genuineMatrix
    let h := cyclic_localDisjoint 1
    let ha := cyclic_analytic 1
    let A := ThinPartAmbientL2.canonicalCover Γ h
    let B := ThinPartAmbientL2.canonicalCover (conjugated Γ (nativeSL2 p)) (localDisjoint Γ (nativeSL2 p) h)
    ∃ u : ScalarH1 A ha,
      h1Pull Γ p h ha A B u ≠ 0 ∧
      ‖value B (analyticAction Γ p ha) (h1Pull Γ p h ha A B u)‖^2 = 1 := by
  dsimp only
  obtain ⟨u,hu,hm⟩ := genuine_cyclic_scalar
  refine ⟨u,?_,?_⟩
  · exact fun hz => hu ((h1LinearEquiv _ _ _ _ _ _).injective (hz.trans (map_zero _).symm))
  · have hn := (scalarL2Equiv (periodGroup 1) ThinPartHyperbolicNormalForm.genuineMatrix
      (cyclic_localDisjoint 1) (cyclic_analytic 1)).norm_map
      (value (ThinPartAmbientL2.canonicalCover (periodGroup 1) (cyclic_localDisjoint 1)) (cyclic_analytic 1) u)
    exact (congrArg (fun r : ℝ => r^2) hn).trans hm

end Bolza.ThinPartConjugatedH1
