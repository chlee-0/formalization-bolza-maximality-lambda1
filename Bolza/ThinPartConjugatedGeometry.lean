/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAxisSeparation

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartConjugatedGeometry
open Topology Set MeasureTheory Filter Bundle
open scoped UpperHalfPlane MatrixGroups ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartConjugatedAction
open ThinPartUniformizingAction
local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (p : SL(2,ℝ))
local notation "Γp" => conjugated Γ (nativeSL2 p)

/-- Actual matrix conjugation preserves the analytic native action. -/
theorem analyticAction (ha : AnalyticAction Γ) : AnalyticAction Γp := by
  rintro ⟨g,hg⟩
  obtain ⟨k,hk,hkg⟩ := hg
  have he : (nativeSL2 p)⁻¹*k*nativeSL2 p = g := by simpa [MulAut.conj_apply] using hkg
  change ContMDiff C C ω (g : ℍ → ℍ)
  rw [← he]
  have hi : ContMDiff C C ω ((nativeSL2 p)⁻¹ : ℍ ≃ᵢ ℍ) := by
    rw [← map_inv]
    exact nativeSL2_analytic p⁻¹
  exact hi.comp ((ha ⟨k,hk⟩).comp (nativeSL2_analytic p))

/-- The existing forward quotient homeomorphism has its actual projection formula. -/
theorem forward_projection (z : ℍ) :
    quotientHomeomorph Γ (nativeSL2 p) (ambientProjection Γp z) =
      ambientProjection Γ (nativeSL2 p z) := rfl

theorem backward_projection (z : ℍ) :
    (quotientHomeomorph Γ (nativeSL2 p)).symm (ambientProjection Γ z) =
      ambientProjection Γp ((nativeSL2 p).symm z) := rfl

/-- Actual inverse branches give forward analyticity, beyond the earlier topological map. -/
theorem forward_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
    ContMDiff P P ω (quotientHomeomorph Γ (nativeSL2 p)) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  intro q
  let z := q.out
  have hq : q ∈ (branch Γp (localDisjoint Γ (nativeSL2 p) h) z).source := by
    have hh := branch_source Γp (localDisjoint Γ (nativeSL2 p) h) z
    simpa only [z,ambientProjection,Quotient.out_eq] using hh
  have hr := ((projection_analytic Γ h ha) (nativeSL2 p (branch Γp (localDisjoint Γ (nativeSL2 p) h) z q))).comp q
    ((nativeSL2_analytic p (branch Γp (localDisjoint Γ (nativeSL2 p) h) z q)).comp q
      (branch_analytic Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha) z q hq))
  apply hr.congr_of_eventuallyEq
  filter_upwards [(branch Γp (localDisjoint Γ (nativeSL2 p) h) z).open_source.mem_nhds hq] with u hu
  symm
  change ambientProjection Γ (nativeSL2 p (branch Γp (localDisjoint Γ (nativeSL2 p) h) z u)) = _
  rw [← forward_projection Γ p,branch_section Γp (localDisjoint Γ (nativeSL2 p) h) z u hu]

/-- The actual inverse quotient map is analytic too. -/
theorem backward_analytic (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
    ContMDiff P P ω (quotientHomeomorph Γ (nativeSL2 p)).symm := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  have hi : ContMDiff C C ω ((nativeSL2 p).symm : ℍ → ℍ) := by
    change ContMDiff C C ω ((nativeSL2 p)⁻¹ : ℍ ≃ᵢ ℍ)
    rw [← map_inv]
    exact nativeSL2_analytic p⁻¹
  intro q
  let z := q.out
  have hq : q ∈ (branch Γ h z).source := by
    have hh := branch_source Γ h z
    simpa only [z,ambientProjection,Quotient.out_eq] using hh
  have hr := ((projection_analytic Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)) ((nativeSL2 p).symm (branch Γ h z q))).comp q
    ((hi (branch Γ h z q)).comp q (branch_analytic Γ h ha z q hq))
  apply hr.congr_of_eventuallyEq
  filter_upwards [(branch Γ h z).open_source.mem_nhds hq] with u hu
  symm
  change ambientProjection Γp ((nativeSL2 p).symm (branch Γ h z u)) = _
  rw [← backward_projection Γ p,branch_section Γ h z u hu]

/-- Differentiate the actual projection intertwining identity. -/
theorem forward_projection_tangent (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (z : ℍ) (v : TangentSpace C z) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
    mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) (ambientProjection Γp z)
      (mfderiv C P (ambientProjection Γp) z v) =
      mfderiv C P (ambientProjection Γ) (nativeSL2 p z) (mfderiv C C (nativeSL2 p) z v) := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  have he : (quotientHomeomorph Γ (nativeSL2 p)) ∘ ambientProjection Γp =
      ambientProjection Γ ∘ nativeSL2 p := rfl
  have hd := congrArg (fun f : ℍ → Ambient Γ => mfderiv C P f z v) he
  rw [mfderiv_comp z ((forward_analytic Γ p h ha).mdifferentiable (by simp) _)
      ((projection_analytic Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)).mdifferentiable (by simp) z),
    mfderiv_comp z ((projection_analytic Γ h ha).mdifferentiable (by simp) _)
      ((nativeSL2_analytic p).mdifferentiable (by simp) z)] at hd
  exact hd

/-- Full tangent metric transport is derived from actual native projection laws. -/
theorem forward_metric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (q : Ambient Γp) (v u : Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
    ThinPartAmbientMetric.metricMap Γ h ha (quotientHomeomorph Γ (nativeSL2 p) q)
      (mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) q v)
      (mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) q u) =
      ThinPartAmbientMetric.metricMap Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha) q v u := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  induction q using Quotient.inductionOn with | h z =>
    change ThinPartAmbientMetric.metricMap Γ h ha
      (quotientHomeomorph Γ (nativeSL2 p) (ambientProjection Γp z))
      (mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) (ambientProjection Γp z) v)
      (mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) (ambientProjection Γp z) u) =
      ThinPartAmbientMetric.metricMap Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
        (ambientProjection Γp z) v u
    obtain ⟨a,rfl⟩ := (projection_tangent_bijective Γp (localDisjoint Γ (nativeSL2 p) h)
      (analyticAction Γ p ha) z).surjective v
    obtain ⟨b,rfl⟩ := (projection_tangent_bijective Γp (localDisjoint Γ (nativeSL2 p) h)
      (analyticAction Γ p ha) z).surjective u
    rw [forward_projection_tangent Γ p h ha,forward_projection_tangent Γ p h ha,forward_projection Γ p,
      ThinPartAmbientMetric.metric_projection Γ h ha,
      ThinPartAmbientMetric.metric_projection Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)]
    exact ThinPartAmbientMetric.isometry_metric (nativeSL2 p) ((nativeSL2_analytic p).of_le (by simp)) z a b

/-- The actual native SL2 coordinate change preserves the library hyperbolic measure. -/
theorem native_measurePreserving : MeasurePreserving (nativeSL2 p) (volume : Measure ℍ) volume := by
  change MeasurePreserving ((Matrix.SpecialLinearGroup.mapGL ℝ p) • ·) volume volume
  exact measurePreserving_smul _ _

/-- Common actual injective domains for both conjugate projections. -/
def patch (h : LocalDisjoint Γ) (z : ℍ) : Set ℍ :=
  (branch Γp (localDisjoint Γ (nativeSL2 p) h) z).target ∩
    (nativeSL2 p) ⁻¹' (branch Γ h (nativeSL2 p z)).target

theorem patch_open (h : LocalDisjoint Γ) (z : ℍ) : IsOpen (patch Γ p h z) :=
  (branch Γp (localDisjoint Γ (nativeSL2 p) h) z).open_target.inter
    ((branch Γ h (nativeSL2 p z)).open_target.preimage (nativeSL2 p).continuous)

theorem patch_center (h : LocalDisjoint Γ) (z : ℍ) : z ∈ patch Γ p h z :=
  ⟨(projection_localHomeomorph Γp (localDisjoint Γ (nativeSL2 p) h)).self_mem_localInverseAt_target,
    (projection_localHomeomorph Γ h).self_mem_localInverseAt_target⟩

def sourcePatch (h : LocalDisjoint Γ) (z : ℍ) : Set (Ambient Γp) :=
  ambientProjection Γp '' patch Γ p h z

def targetPatch (h : LocalDisjoint Γ) (z : ℍ) : Set (Ambient Γ) :=
  quotientHomeomorph Γ (nativeSL2 p) '' sourcePatch Γ p h z

theorem sourcePatch_open (h : LocalDisjoint Γ) (z : ℍ) : IsOpen (sourcePatch Γ p h z) :=
  ambientProjection_open Γp _ (patch_open Γ p h z)

theorem targetPatch_open (h : LocalDisjoint Γ) (z : ℍ) : IsOpen (targetPatch Γ p h z) :=
  (quotientHomeomorph Γ (nativeSL2 p)).isOpenMap _ (sourcePatch_open Γ p h z)

theorem targetPatch_native (h : LocalDisjoint Γ) (z : ℍ) :
    targetPatch Γ p h z = ambientProjection Γ '' (nativeSL2 p '' patch Γ p h z) := by
  rw [targetPatch,sourcePatch,Set.image_image,Set.image_image]
  rfl

theorem patch_preimage (h : LocalDisjoint Γ) (z : ℍ) :
    quotientHomeomorph Γ (nativeSL2 p) ⁻¹' targetPatch Γ p h z = sourcePatch Γ p h z :=
  Set.preimage_image_eq _ (quotientHomeomorph Γ (nativeSL2 p)).injective

/-- Restrict the actual native projection law to any open subset of its injective branch. -/
theorem projection_open_measurePreserving (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (z : ℍ) (U : Set ℍ) (ho : IsOpen U) (hs : U ⊆ (branch Γ h z).target) :
    MeasurePreserving (ambientProjection Γ) (volume.restrict U)
      ((ThinPartAmbientVolume.metricVolume Γ h).restrict (ambientProjection Γ '' U)) := by
  have hi : InjOn (ambientProjection Γ) (branch Γ h z).target := by
    have hh := (branch Γ h z).symm.injOn
    change InjOn (branch Γ h z).symm (branch Γ h z).target at hh
    rwa [branch_symm] at hh
  have him : ambientProjection Γ '' (branch Γ h z).target = (branch Γ h z).source := by
    have hh := (branch Γ h z).symm.image_source_eq_target
    change (branch Γ h z).symm '' (branch Γ h z).target = (branch Γ h z).source at hh
    rwa [branch_symm] at hh
  exact ThinPartCollarVolume.restrict_injective_image (ambientProjection Γ) volume
    (ThinPartAmbientVolume.metricVolume Γ h) _ U _ (ambientProjection_continuous Γ).measurable
    hi him (ThinPartAmbientVolume.projection_branch_measurePreserving Γ h ha z) hs
    (ambientProjection_open Γ U ho).measurableSet

/-- Actual native volume transport on the common patch. -/
theorem native_patch_measurePreserving (h : LocalDisjoint Γ) (z : ℍ) :
    MeasurePreserving (nativeSL2 p) (volume.restrict (patch Γ p h z))
      (volume.restrict (nativeSL2 p '' patch Γ p h z)) := by
  have he : nativeSL2 p '' (univ : Set ℍ) = univ := by
    simpa only [Set.image_univ] using (nativeSL2 p).surjective.range_eq
  exact ThinPartCollarVolume.restrict_injective_image (nativeSL2 p) volume volume univ
    (patch Γ p h z) univ (nativeSL2 p).continuous.measurable (nativeSL2 p).injective.injOn
    he (by simpa only [Measure.restrict_univ] using native_measurePreserving p) (Set.subset_univ _)
    ((nativeSL2 p).toHomeomorph.isOpenMap _ (patch_open Γ p h z)).measurableSet

/-- The actual forward quotient map preserves the installed volumes on every common patch. -/
theorem patch_measurePreserving (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) :
    MeasurePreserving (quotientHomeomorph Γ (nativeSL2 p))
      ((ThinPartAmbientVolume.metricVolume Γp (localDisjoint Γ (nativeSL2 p) h)).restrict
        (sourcePatch Γ p h z))
      ((ThinPartAmbientVolume.metricVolume Γ h).restrict (targetPatch Γ p h z)) := by
  have hsource := projection_open_measurePreserving Γp (localDisjoint Γ (nativeSL2 p) h)
    (analyticAction Γ p ha) z (patch Γ p h z) (patch_open Γ p h z) (fun u hu => hu.1)
  have htarget := projection_open_measurePreserving Γ h ha (nativeSL2 p z)
    (nativeSL2 p '' patch Γ p h z)
    ((nativeSL2 p).toHomeomorph.isOpenMap _ (patch_open Γ p h z)) (by
      rintro u ⟨v,hv,rfl⟩; exact hv.2)
  have hcomp := htarget.comp (native_patch_measurePreserving Γ p h z)
  refine ⟨(quotientHomeomorph Γ (nativeSL2 p)).continuous.measurable,?_⟩
  change Measure.map (quotientHomeomorph Γ (nativeSL2 p))
    ((ThinPartAmbientVolume.metricVolume Γp (localDisjoint Γ (nativeSL2 p) h)).restrict
      (ambientProjection Γp '' patch Γ p h z)) = _
  rw [← hsource.map_eq,Measure.map_map (quotientHomeomorph Γ (nativeSL2 p)).continuous.measurable hsource.measurable,
    targetPatch_native]
  exact hcomp.map_eq

/-- Actual common target patches cover the entire original quotient. -/
theorem target_patches_cover (h : LocalDisjoint Γ) : (⋃ z : ℍ, targetPatch Γ p h z) = univ := by
  apply Set.eq_univ_of_forall
  intro q
  let z := (nativeSL2 p).symm q.out
  apply Set.mem_iUnion.mpr
  refine ⟨z,ambientProjection Γp z,⟨z,patch_center Γ p h z,rfl⟩,?_⟩
  rw [forward_projection]
  simp only [z,IsometryEquiv.apply_symm_apply,ambientProjection,Quotient.out_eq]

theorem countable_target_patches (h : LocalDisjoint Γ) :
    ∃ S : Set ℍ, S.Countable ∧ (⋃ z ∈ S, targetPatch Γ p h z) = univ := by
  letI := ThinPartAmbientVolume.second_countable Γ
  have hc : univ ⊆ ⋃ z : ℍ, targetPatch Γ p h z := by rw [target_patches_cover]
  obtain ⟨S,hS,hcov⟩ := isLindelof_univ.elim_countable_subcover
    (targetPatch Γ p h) (targetPatch_open Γ p h) hc
  exact ⟨S,hS,Set.eq_univ_of_forall (fun q => hcov (Set.mem_univ q))⟩

/-- Full installed Gram-volume preservation follows from countably many actual native patches. -/
theorem forward_measurePreserving (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    MeasurePreserving (quotientHomeomorph Γ (nativeSL2 p))
      (ThinPartAmbientVolume.metricVolume Γp (localDisjoint Γ (nativeSL2 p) h))
      (ThinPartAmbientVolume.metricVolume Γ h) := by
  have hm := (quotientHomeomorph Γ (nativeSL2 p)).continuous.measurable
  have hp : ∀ z, (Measure.map (quotientHomeomorph Γ (nativeSL2 p))
      (ThinPartAmbientVolume.metricVolume Γp (localDisjoint Γ (nativeSL2 p) h))).restrict
        (targetPatch Γ p h z) = (ThinPartAmbientVolume.metricVolume Γ h).restrict (targetPatch Γ p h z) := by
    intro z
    rw [Measure.restrict_map hm (targetPatch_open Γ p h z).measurableSet,patch_preimage]
    exact (patch_measurePreserving Γ p h ha z).map_eq
  obtain ⟨S,hS,hcov⟩ := countable_target_patches Γ p h
  have he := (Measure.restrict_biUnion_congr hS).mpr (fun z _ => hp z)
  rw [hcov,Measure.restrict_univ,Measure.restrict_univ] at he
  exact ⟨hm,he⟩

/-- Actual normalized and original total areas agree; finiteness or area4pi is not assumed. -/
theorem total_volume (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    ThinPartAmbientVolume.metricVolume Γp (localDisjoint Γ (nativeSL2 p) h) univ =
      ThinPartAmbientVolume.metricVolume Γ h univ := by
  have hh := congrArg (fun μ : Measure (Ambient Γ) => μ univ) (forward_measurePreserving Γ p h ha).map_eq
  simpa only [Measure.map_apply (quotientHomeomorph Γ (nativeSL2 p)).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ] using hh

open scoped Bundle in
/-- The installed Riemannian fiber inner products are preserved, with both bundles explicit. -/
theorem forward_inner (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (q : Ambient Γp) (v u : Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    @inner ℝ (TangentSpace P (quotientHomeomorph Γ (nativeSL2 p) q)) _
      (mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) q v)
      (mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) q u) =
      @inner ℝ (TangentSpace P q) _ v u := by
  exact forward_metric Γ p h ha q v u

open scoped Bundle in
/-- Pointwise installed tangent norms, not merely their coordinate expressions, agree. -/
theorem forward_norm (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (q : Ambient Γp) (v : Plane) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    @norm (TangentSpace P (quotientHomeomorph Γ (nativeSL2 p) q)) _
      (mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) q v) = @norm (TangentSpace P q) _ v := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  have hh := forward_inner Γ p h ha q v v
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hh
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hh

/-- Actual Bochner integrals transfer under the installed full-volume law. -/
theorem forward_integral (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (f : Ambient Γ → ℝ) (hf : AEStronglyMeasurable f (ThinPartAmbientVolume.metricVolume Γ h)) :
    (∫ q, f (quotientHomeomorph Γ (nativeSL2 p) q)
      ∂ThinPartAmbientVolume.metricVolume Γp (localDisjoint Γ (nativeSL2 p) h)) =
      ∫ q, f q ∂ThinPartAmbientVolume.metricVolume Γ h := by
  have hm := forward_measurePreserving Γ p h ha
  rw [← hm.map_eq] at hf ⊢
  exact (integral_map hm.aemeasurable hf).symm

theorem forward_integrable_iff (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (f : Ambient Γ → ℝ) (hf : AEStronglyMeasurable f (ThinPartAmbientVolume.metricVolume Γ h)) :
    Integrable (fun q => f (quotientHomeomorph Γ (nativeSL2 p) q))
      (ThinPartAmbientVolume.metricVolume Γp (localDisjoint Γ (nativeSL2 p) h)) ↔
      Integrable f (ThinPartAmbientVolume.metricVolume Γ h) :=
  (forward_measurePreserving Γ p h ha).integrable_comp hf

theorem forward_memLp_iff (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (f : Ambient Γ → ℝ) (r : ℝ≥0∞) (hf : AEStronglyMeasurable f (ThinPartAmbientVolume.metricVolume Γ h)) :
    MemLp (fun q => f (quotientHomeomorph Γ (nativeSL2 p) q)) r
      (ThinPartAmbientVolume.metricVolume Γp (localDisjoint Γ (nativeSL2 p) h)) ↔
      MemLp f r (ThinPartAmbientVolume.metricVolume Γ h) := by
  have hm := forward_measurePreserving Γ p h ha
  rw [← hm.map_eq] at hf ⊢
  exact (memLp_map_measure_iff hf hm.aemeasurable).symm

/-- An actual nondiagonal change of coordinates transports a genuine native unit tangent. -/
theorem genuine_cyclic_unit :
    let Γ := periodGroup 1
    let p := ThinPartHyperbolicNormalForm.genuineMatrix
    let h := cyclic_localDisjoint 1
    let ha := cyclic_analytic 1
    let Δ := conjugated Γ (nativeSL2 p)
    letI := chartedSpace Γ h
    letI := chartedSpace Δ (localDisjoint Γ (nativeSL2 p) h)
    let v := mfderiv C P (ambientProjection Δ) UpperHalfPlane.I
      ((ThinPartFermiCovering.complexTangent UpperHalfPlane.I).symm 1)
    ThinPartAmbientMetric.metricMap Γ h ha
      (quotientHomeomorph Γ (nativeSL2 p) (ambientProjection Δ UpperHalfPlane.I))
      (mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) (ambientProjection Δ UpperHalfPlane.I) v)
      (mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) (ambientProjection Δ UpperHalfPlane.I) v) = 1 := by
  dsimp only
  rw [forward_metric,ThinPartAmbientMetric.metric_projection]
  have hv : ThinPartFermiCovering.realTangent UpperHalfPlane.I
      ((ThinPartFermiCovering.complexTangent UpperHalfPlane.I).symm 1) = (1,0) := by
    change Complex.equivRealProdCLM (ThinPartFermiCovering.complexTangent UpperHalfPlane.I
      ((ThinPartFermiCovering.complexTangent UpperHalfPlane.I).symm 1)) = (1,0)
    rw [ContinuousLinearEquiv.apply_symm_apply]
    rfl
  rw [hv]
  norm_num [ThinPartFermi.upperMetric]

/-- The earlier named normalized quotient homeomorphism preserves the actual installed volume. -/
theorem normalized_measurePreserving (Λ : Subgroup SL(2,ℝ)) (p : SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ] :
    MeasurePreserving (normalizedHomeomorph Λ p)
      (ThinPartAmbientVolume.metricVolume (nativeGroup (ThinPartHyperbolicNormalForm.normalizedGroup Λ p))
        (normalized_localDisjoint Λ p))
      (ThinPartAmbientVolume.metricVolume (nativeGroup Λ) (nativeGroup_localDisjoint Λ)) := by
  have transfer (Δ : Subgroup (ℍ ≃ᵢ ℍ))
      (he : Δ = conjugated (nativeGroup Λ) (nativeSL2 p)) (hd : LocalDisjoint Δ) :
      MeasurePreserving
        (Eq.mpr (congrArg (fun D => Ambient D ≃ₜ Ambient (nativeGroup Λ)) he)
          (quotientHomeomorph (nativeGroup Λ) (nativeSL2 p)) : Ambient Δ ≃ₜ Ambient (nativeGroup Λ))
        (ThinPartAmbientVolume.metricVolume Δ hd)
        (ThinPartAmbientVolume.metricVolume (nativeGroup Λ) (nativeGroup_localDisjoint Λ)) := by
    subst Δ
    exact forward_measurePreserving (nativeGroup Λ) p (nativeGroup_localDisjoint Λ) (nativeGroup_analytic Λ)
  exact transfer _ (nativeGroup_normalized Λ p) (normalized_localDisjoint Λ p)

/-- Matrix normalization changes neither actual finite nor infinite total Gram area. -/
theorem normalized_total_volume (Λ : Subgroup SL(2,ℝ)) (p : SL(2,ℝ))
    [DiscreteTopology Λ] [IsMulTorsionFree Λ] :
    ThinPartAmbientVolume.metricVolume (nativeGroup (ThinPartHyperbolicNormalForm.normalizedGroup Λ p))
        (normalized_localDisjoint Λ p) univ =
      ThinPartAmbientVolume.metricVolume (nativeGroup Λ) (nativeGroup_localDisjoint Λ) univ := by
  have hh := congrArg (fun μ : Measure (Ambient (nativeGroup Λ)) => μ univ)
    (normalized_measurePreserving Λ p).map_eq
  simpa only [Measure.map_apply (normalizedHomeomorph Λ p).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ] using hh

/-- Every actual C1 ambient path has exactly the same installed length after conjugation. -/
theorem forward_pathELength (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (G : ℝ → Ambient Γp)
    (hG : letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h); ContMDiff 𝓘(ℝ,ℝ) P 1 G) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    Manifold.pathELength P (quotientHomeomorph Γ (nativeSL2 p) ∘ G) 0 1 = Manifold.pathELength P G 0 1 := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  rw [Manifold.pathELength_eq_lintegral_mfderiv_Icc,Manifold.pathELength_eq_lintegral_mfderiv_Icc]
  apply lintegral_congr
  intro t
  rw [mfderiv_comp t ((forward_analytic Γ p h ha).mdifferentiable (by simp) _) (hG.mdifferentiable (by simp) t)]
  rw [← ofReal_norm,← ofReal_norm]
  congr 1
  change @norm (TangentSpace P (quotientHomeomorph Γ (nativeSL2 p) (G t))) _
      (mfderiv P P (quotientHomeomorph Γ (nativeSL2 p)) (G t) (mfderiv 𝓘(ℝ,ℝ) P G t 1)) =
    @norm (TangentSpace P (G t)) _ (mfderiv 𝓘(ℝ,ℝ) P G t 1)
  exact forward_norm Γ p h ha (G t) (mfderiv 𝓘(ℝ,ℝ) P G t 1)

/-- Every original C1 path has the same length under the actual inverse coordinate change. -/
theorem backward_pathELength (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (G : ℝ → Ambient Γ) (hG : letI := chartedSpace Γ h; ContMDiff 𝓘(ℝ,ℝ) P 1 G) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    Manifold.pathELength P ((quotientHomeomorph Γ (nativeSL2 p)).symm ∘ G) 0 1 = Manifold.pathELength P G 0 1 := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  have hh := forward_pathELength Γ p h ha ((quotientHomeomorph Γ (nativeSL2 p)).symm ∘ G)
    (((backward_analytic Γ p h ha).of_le (by simp)).comp hG)
  have he : quotientHomeomorph Γ (nativeSL2 p) ∘ ((quotientHomeomorph Γ (nativeSL2 p)).symm ∘ G) = G := by
    funext t
    exact (quotientHomeomorph Γ (nativeSL2 p)).apply_symm_apply (G t)
  rw [he] at hh
  exact hh.symm

/-- The actual forward map cannot increase the intrinsic Riemannian distance. -/
theorem forward_distance_le (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (x y : Ambient Γp) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    Manifold.riemannianEDist P (quotientHomeomorph Γ (nativeSL2 p) x)
      (quotientHomeomorph Γ (nativeSL2 p) y) ≤ Manifold.riemannianEDist P x y := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  apply le_of_forall_gt
  intro r hr
  obtain ⟨G,h₀,h₁,hG,hlen,_,_⟩ := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hb := Manifold.riemannianEDist_le_pathELength (I := P)
    (γ := quotientHomeomorph Γ (nativeSL2 p) ∘ G)
    (((forward_analytic Γ p h ha).of_le (by simp)).comp hG).contMDiffOn
    (congrArg (quotientHomeomorph Γ (nativeSL2 p)) h₀)
    (congrArg (quotientHomeomorph Γ (nativeSL2 p)) h₁) zero_le_one
  rw [forward_pathELength Γ p h ha G hG] at hb
  exact hb.trans_lt hlen

/-- Full intrinsic Riemannian distance is preserved by the actual analytic quotient conjugation. -/
theorem forward_distance (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (x y : Ambient Γp) :
    letI := chartedSpace Γ h
    letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
    letI := analytic_manifold Γ h ha
    letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
      ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
    Manifold.riemannianEDist P (quotientHomeomorph Γ (nativeSL2 p) x)
      (quotientHomeomorph Γ (nativeSL2 p) y) = Manifold.riemannianEDist P x y := by
  letI := chartedSpace Γ h
  letI := chartedSpace Γp (localDisjoint Γ (nativeSL2 p) h)
  letI := analytic_manifold Γ h ha
  letI := analytic_manifold Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γp => TangentSpace P q) :=
    ThinPartAmbientMetric.bundle Γp (localDisjoint Γ (nativeSL2 p) h) (analyticAction Γ p ha)
  apply le_antisymm (forward_distance_le Γ p h ha x y)
  apply le_of_forall_gt
  intro r hr
  obtain ⟨G,h₀,h₁,hG,hlen,_,_⟩ := Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hr zero_lt_one
  have hx : ((quotientHomeomorph Γ (nativeSL2 p)).symm ∘ G) 0 = x := by
    change (quotientHomeomorph Γ (nativeSL2 p)).symm (G 0) = x
    rw [h₀,Homeomorph.symm_apply_apply]
  have hy : ((quotientHomeomorph Γ (nativeSL2 p)).symm ∘ G) 1 = y := by
    change (quotientHomeomorph Γ (nativeSL2 p)).symm (G 1) = y
    rw [h₁,Homeomorph.symm_apply_apply]
  have hb := Manifold.riemannianEDist_le_pathELength (I := P)
    (γ := (quotientHomeomorph Γ (nativeSL2 p)).symm ∘ G)
    (((backward_analytic Γ p h ha).of_le (by simp)).comp hG).contMDiffOn hx hy zero_le_one
  rw [backward_pathELength Γ p h ha G hG] at hb
  exact hb.trans_lt hlen

end Bolza.ThinPartConjugatedGeometry
