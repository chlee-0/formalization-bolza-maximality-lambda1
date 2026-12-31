/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientVolume

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartCollarVolume
open Topology MeasureTheory Set Filter
open scoped UpperHalfPlane ENNReal
open ThinPartFermi ThinPartFermiQuotient ThinPartEmbeddedCollar ThinPartAmbientCharts

/-- Restrict an actual local measure-preserving injection to a smaller image. -/
theorem restrict_injective_image {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (f : A → B) (μ : Measure A) (ν : Measure B) (U S : Set A)
    (T : Set B) (hf : Measurable f) (hi : InjOn f U) (hT : f '' U = T)
    (hm : MeasurePreserving f (μ.restrict U) (ν.restrict T))
    (hs : S ⊆ U) (hmS : MeasurableSet (f '' S)) :
    MeasurePreserving f (μ.restrict S) (ν.restrict (f '' S)) := by
  have hh := hm.restrict_preimage hmS
  have he : f ⁻¹' (f '' S) ∩ U = S := by
    ext x
    constructor
    · rintro ⟨⟨y,hy,he⟩,hx⟩
      exact hi (hs hy) hx he ▸ hy
    · intro hx
      exact ⟨⟨x,hx,rfl⟩,hs hx⟩
  have ht : f '' S ⊆ T := hT ▸ Set.image_mono hs
  rw [Measure.restrict_restrict (hf hmS),Measure.restrict_restrict hmS,he,
    Set.inter_eq_left.mpr ht] at hh
  exact hh

variable (ell : ℝ) [NeZero ell]

/-- Each actual angular strip projection preserves native hyperbolic and cylinder metric volume. -/
theorem cylinder_projection_measurePreserving (hell : 0 < ell) (a : ℝ) :
    MeasurePreserving (quotientMap ell)
      (volume.restrict (ThinPartFermiCovering.localProjection ell a).source)
      ((ThinPartFermiMetricVolume.metricVolume ell).restrict
        (ThinPartFermiCovering.localProjection ell a).target) := by
  rw [ThinPartFermiMetricVolume.metricVolume_eq_area ell hell,
    ThinPartFermiCovering.localProjection_target]
  have hl := (ThinPartFermiVolume.lift_measurePreserving ell hell).restrict_preimage
    (ThinPartFermiCovering.localProjection ell a).open_source.measurableSet
  have he : lift ell ⁻¹' (ThinPartFermiCovering.localProjection ell a).source =
      (ThinPartFermiQuotient.localChart ell (NeZero.ne ell) a).target := by
    ext p
    rw [ThinPartFermiCovering.localProjection_source,ThinPartFermiQuotient.localChart_target]
    simp only [Set.mem_preimage,Set.mem_setOf_eq,Set.mem_prod,Set.mem_univ,true_and]
    rw [inverse_left ell (NeZero.ne ell)]
  rw [he] at hl
  have hc := ThinPartFermiMetricVolume.chart_measurePreserving ell hell a
  rw [ThinPartFermiMetricVolume.coordinateVolume_eq ell hell] at hc
  have hf : ((ThinPartFermiQuotient.localChart ell (NeZero.ne ell) a).symm : Plane → Space ell) =
      quotientMap ell ∘ lift ell := funext (ThinPartFermiQuotient.localChart_symm ell (NeZero.ne ell) a)
  refine ⟨(quotientMap_continuous ell).measurable,?_⟩
  rw [hf] at hc
  rw [← hl.map_eq,Measure.map_map (quotientMap_continuous ell).measurable hl.measurable]
  exact hc.map_eq

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- Actual common injective native domain, also restricted to the intended collar strip. -/
def patch (h : LocalDisjoint Γ) (W : ℝ) (z : ℍ) : Set ℍ :=
  (branch Γ h z).target ∩
    (ThinPartFermiCovering.localProjection ell ((inverse ell z).2-1/2)).source ∩ upperStrip W

theorem patch_open (h : LocalDisjoint Γ) (W : ℝ) (z : ℍ) : IsOpen (patch ell Γ h W z) :=
  ((branch Γ h z).open_target.inter
    (ThinPartFermiCovering.localProjection ell ((inverse ell z).2-1/2)).open_source).inter
      (upperStrip_open W)

theorem patch_center (h : LocalDisjoint Γ) (W : ℝ) (z : ℍ) (hz : z ∈ upperStrip W) :
    z ∈ patch ell Γ h W z :=
  ⟨⟨(projection_localHomeomorph Γ h).self_mem_localInverseAt_target,
    ThinPartFermiCovering.localProjection_cover ell z⟩,hz⟩

def cylinderPatch (h : LocalDisjoint Γ) (W : ℝ) (z : ℍ) : Set (Space ell) :=
  quotientMap ell '' patch ell Γ h W z

def ambientPatch (h : LocalDisjoint Γ) (W : ℝ) (z : ℍ) : Set (Ambient Γ) :=
  ambientProjection Γ '' patch ell Γ h W z

theorem cylinderPatch_open (h : LocalDisjoint Γ) (W : ℝ) (z : ℍ) :
    IsOpen (cylinderPatch ell Γ h W z) :=
  (quotientMap_openQuotient ell (NeZero.ne ell)).isOpenMap _ (patch_open ell Γ h W z)

theorem ambientPatch_open (h : LocalDisjoint Γ) (W : ℝ) (z : ℍ) :
    IsOpen (ambientPatch ell Γ h W z) :=
  ambientProjection_open Γ _ (patch_open ell Γ h W z)

theorem cylinderPatch_subset (h : LocalDisjoint Γ) (W : ℝ) (z : ℍ) :
    cylinderPatch ell Γ h W z ⊆ strip ell W := by
  rintro q ⟨u,hu,rfl⟩
  exact hu.2

theorem ambientPatch_subset (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (z : ℍ) :
    ambientPatch ell Γ h W z ⊆ Set.range (collarMap ell Γ hΓ W) := by
  rw [collar_range]
  exact Set.image_mono (fun u hu => hu.2)

/-- The actual ambient local projection law on the common native patch. -/
theorem patch_ambient_measurePreserving (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (W : ℝ) (z : ℍ) :
    MeasurePreserving (ambientProjection Γ) (volume.restrict (patch ell Γ h W z))
      ((ThinPartAmbientVolume.metricVolume Γ h).restrict (ambientPatch ell Γ h W z)) := by
  have hi : InjOn (ambientProjection Γ) (branch Γ h z).target := by
    have hh := (branch Γ h z).symm.injOn
    change InjOn (branch Γ h z).symm (branch Γ h z).target at hh
    rwa [branch_symm] at hh
  have him : ambientProjection Γ '' (branch Γ h z).target = (branch Γ h z).source := by
    have hh := (branch Γ h z).symm.image_source_eq_target
    change (branch Γ h z).symm '' (branch Γ h z).target = (branch Γ h z).source at hh
    rwa [branch_symm] at hh
  exact restrict_injective_image (ambientProjection Γ) volume (ThinPartAmbientVolume.metricVolume Γ h)
    (branch Γ h z).target (patch ell Γ h W z) (branch Γ h z).source
    (ambientProjection_continuous Γ).measurable hi him
    (ThinPartAmbientVolume.projection_branch_measurePreserving Γ h ha z)
    (fun u hu => hu.1.1) (ambientPatch_open ell Γ h W z).measurableSet

/-- The same actual native patch projects to the existing cylinder metric volume. -/
theorem patch_cylinder_measurePreserving (hell : 0 < ell) (h : LocalDisjoint Γ)
    (W : ℝ) (z : ℍ) :
    MeasurePreserving (quotientMap ell) (volume.restrict (patch ell Γ h W z))
      ((ThinPartFermiMetricVolume.metricVolume ell).restrict (cylinderPatch ell Γ h W z)) := by
  let e := ThinPartFermiCovering.localProjection ell ((inverse ell z).2-1/2)
  have he : (e : ℍ → Space ell) = quotientMap ell :=
    funext (ThinPartFermiCovering.localProjection_apply ell _)
  have hi : InjOn (quotientMap ell) e.source := by rw [← he]; exact e.injOn
  have him : quotientMap ell '' e.source = e.target := by rw [← he]; exact e.image_source_eq_target
  exact restrict_injective_image (quotientMap ell) volume (ThinPartFermiMetricVolume.metricVolume ell)
    e.source (patch ell Γ h W z) e.target (quotientMap_continuous ell).measurable hi him
    (cylinder_projection_measurePreserving ell hell _) (fun u hu => hu.1.2)
    (cylinderPatch_open ell Γ h W z).measurableSet

/-- The actual descended collar map preserves volume on every common native patch. -/
theorem patch_map_measurePreserving (hell : 0 < ell) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (z : ℍ) :
    MeasurePreserving (ambientMap ell Γ hΓ)
      ((ThinPartFermiMetricVolume.metricVolume ell).restrict (cylinderPatch ell Γ h W z))
      ((ThinPartAmbientVolume.metricVolume Γ h).restrict (ambientPatch ell Γ h W z)) := by
  have hc := patch_cylinder_measurePreserving ell Γ hell h W z
  have ha' := patch_ambient_measurePreserving ell Γ h ha W z
  refine ⟨(ambientMap_continuous ell Γ hΓ).measurable,?_⟩
  rw [← hc.map_eq,Measure.map_map (ambientMap_continuous ell Γ hΓ).measurable hc.measurable]
  exact ha'.map_eq

/-- The separation theorem makes the actual descended map injective on the entire collar strip. -/
theorem strip_injOn (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) :
    InjOn (ambientMap ell Γ hΓ) (strip ell W) := by
  intro p hp q hq he
  exact congrArg Subtype.val (collarMap_injective ell Γ hΓ W hsep
    (show collarMap ell Γ hΓ W ⟨p,hp⟩ = collarMap ell Γ hΓ W ⟨q,hq⟩ from he))

/-- Exact preimage of every local patch within the separated collar. -/
theorem patch_preimage (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ) (W : ℝ)
    (hsep : Separated ell Γ W) (z : ℍ) :
    ambientMap ell Γ hΓ ⁻¹' ambientPatch ell Γ h W z ∩ strip ell W =
      cylinderPatch ell Γ h W z := by
  ext q
  constructor
  · rintro ⟨⟨u,hu,he⟩,hq⟩
    have hi : quotientMap ell u = q := strip_injOn ell Γ hΓ W hsep
      (cylinderPatch_subset ell Γ h W z ⟨u,hu,rfl⟩) hq
      (by simpa only [ambientMap_mk] using he)
    exact ⟨u,hu,hi⟩
  · rintro ⟨u,hu,rfl⟩
    exact ⟨⟨u,hu,(ambientMap_mk ell Γ hΓ u).symm⟩,hu.2⟩

/-- Actual native patches cover exactly the embedded collar image. -/
theorem patches_cover (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) :
    (⋃ z : ℍ, ambientPatch ell Γ h W z) = Set.range (collarMap ell Γ hΓ W) := by
  apply Set.Subset.antisymm
  · exact Set.iUnion_subset (ambientPatch_subset ell Γ h hΓ W)
  · rw [collar_range]
    rintro q ⟨z,hz,rfl⟩
    exact Set.mem_iUnion.mpr ⟨z,z,patch_center ell Γ h W z hz,rfl⟩

/-- A derived countable subcover of actual collar patches, with no finite-cover replacement. -/
theorem countable_patches (h : LocalDisjoint Γ) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) :
    ∃ S : Set ℍ, S.Countable ∧
      (⋃ z ∈ S, ambientPatch ell Γ h W z) = Set.range (collarMap ell Γ hΓ W) := by
  letI := ThinPartAmbientVolume.second_countable Γ
  obtain ⟨S,hS,hcov⟩ :=
    (HereditarilyLindelofSpace.isLindelof (Set.range (collarMap ell Γ hΓ W))).elim_countable_subcover
      (ambientPatch ell Γ h W) (ambientPatch_open ell Γ h W)
      (by rw [patches_cover ell Γ h hΓ W])
  exact ⟨S,hS,Set.Subset.antisymm
    (Set.iUnion_subset (fun z => Set.iUnion_subset (fun _ => ambientPatch_subset ell Γ h hΓ W z))) hcov⟩

/-- Full actual collar metric-volume transport, derived by patching local native laws. -/
theorem collar_measurePreserving (hell : 0 < ell) (h : LocalDisjoint Γ)
    (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W) :
    MeasurePreserving (ambientMap ell Γ hΓ)
      ((ThinPartFermiMetricVolume.metricVolume ell).restrict (strip ell W))
      ((ThinPartAmbientVolume.metricVolume Γ h).restrict (Set.range (collarMap ell Γ hΓ W))) := by
  let F := ambientMap ell Γ hΓ
  let μ := ThinPartFermiMetricVolume.metricVolume ell
  let ν := ThinPartAmbientVolume.metricVolume Γ h
  let R := Set.range (collarMap ell Γ hΓ W)
  have hFm : Measurable F := (ambientMap_continuous ell Γ hΓ).measurable
  have hRm : MeasurableSet R := (collar_range_open ell Γ hΓ W).measurableSet
  have hR : F ⁻¹' R ∩ strip ell W = strip ell W := by
    apply Set.inter_eq_right.mpr
    intro q hq
    exact ⟨⟨q,hq⟩,rfl⟩
  have hs : (Measure.map F (μ.restrict (strip ell W))).restrict R =
      Measure.map F (μ.restrict (strip ell W)) := by
    rw [Measure.restrict_map hFm hRm,Measure.restrict_restrict (hFm hRm),hR]
  obtain ⟨S,hS,hcov⟩ := countable_patches ell Γ h hΓ W
  have hp : ∀ z, (Measure.map F (μ.restrict (strip ell W))).restrict (ambientPatch ell Γ h W z) =
      (ν.restrict R).restrict (ambientPatch ell Γ h W z) := by
    intro z
    rw [Measure.restrict_map hFm (ambientPatch_open ell Γ h W z).measurableSet,
      Measure.restrict_restrict (hFm (ambientPatch_open ell Γ h W z).measurableSet),
      patch_preimage ell Γ h hΓ W hsep z,
      Measure.restrict_restrict_of_subset (ambientPatch_subset ell Γ h hΓ W z)]
    exact (patch_map_measurePreserving ell Γ hell h ha hΓ W z).map_eq
  have he := (Measure.restrict_biUnion_congr hS).mpr (fun z _ => hp z)
  rw [hcov,hs,Measure.restrict_restrict_of_subset (Set.Subset.rfl : R ⊆ R)] at he
  exact ⟨hFm,he⟩

/-- Lower integrals through the entire actual embedded collar. -/
theorem collar_lintegral (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (g : Ambient Γ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ q in strip ell W, g (ambientMap ell Γ hΓ q) ∂ThinPartFermiMetricVolume.metricVolume ell) =
      ∫⁻ y in Set.range (collarMap ell Γ hΓ W), g y ∂ThinPartAmbientVolume.metricVolume Γ h :=
  (collar_measurePreserving ell Γ hell h ha hΓ W hsep).lintegral_comp hg

/-- Bochner transport retains the target a.e. strong measurability hypothesis. -/
theorem collar_integral (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (g : Ambient Γ → ℝ)
    (hg : AEStronglyMeasurable g ((ThinPartAmbientVolume.metricVolume Γ h).restrict
      (Set.range (collarMap ell Γ hΓ W)))) :
    (∫ q in strip ell W, g (ambientMap ell Γ hΓ q) ∂ThinPartFermiMetricVolume.metricVolume ell) =
      ∫ y in Set.range (collarMap ell Γ hΓ W), g y ∂ThinPartAmbientVolume.metricVolume Γ h := by
  have hm := collar_measurePreserving ell Γ hell h ha hΓ W hsep
  rw [← hm.map_eq] at hg ⊢
  exact (integral_map hm.aemeasurable hg).symm

theorem collar_integrable_iff (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (g : Ambient Γ → ℝ)
    (hg : AEStronglyMeasurable g ((ThinPartAmbientVolume.metricVolume Γ h).restrict
      (Set.range (collarMap ell Γ hΓ W)))) :
    Integrable (fun q => g (ambientMap ell Γ hΓ q))
      ((ThinPartFermiMetricVolume.metricVolume ell).restrict (strip ell W)) ↔
    Integrable g ((ThinPartAmbientVolume.metricVolume Γ h).restrict (Set.range (collarMap ell Γ hΓ W))) :=
  (collar_measurePreserving ell Γ hell h ha hΓ W hsep).integrable_comp hg

theorem collar_memLp_iff (hell : 0 < ell) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (g : Ambient Γ → ℝ) (p : ℝ≥0∞)
    (hg : AEStronglyMeasurable g ((ThinPartAmbientVolume.metricVolume Γ h).restrict
      (Set.range (collarMap ell Γ hΓ W)))) :
    MemLp (fun q => g (ambientMap ell Γ hΓ q)) p
      ((ThinPartFermiMetricVolume.metricVolume ell).restrict (strip ell W)) ↔
    MemLp g p ((ThinPartAmbientVolume.metricVolume Γ h).restrict (Set.range (collarMap ell Γ hΓ W))) := by
  have hm := collar_measurePreserving ell Γ hell h ha hΓ W hsep
  rw [← hm.map_eq] at hg ⊢
  exact (memLp_map_measure_iff hg hm.aemeasurable).symm

/-- The existing scalar extension has its literal pullback on every point of the collar. -/
theorem zeroExtension_pullback (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (f : Space ell → ℝ) (q : Space ell) (hq : q ∈ strip ell W) :
    zeroExtension ell Γ hΓ W hsep f (ambientMap ell Γ hΓ q) = f q :=
  zeroExtension_apply ell Γ hΓ W hsep f ⟨q,hq⟩

/-- Global scalar budgets are transported from the actual compact zero extension. -/
theorem zeroExtension_integral [T2Space (Ambient Γ)] (hell : 0 < ell)
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ)
    (W : ℝ) (hsep : Separated ell Γ W) (f : Space ell → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : tsupport f ⊆ strip ell W)
    (Φ : ℝ → ℝ) (hΦ : Continuous Φ) (hΦ0 : Φ 0 = 0) :
    (∫ y, Φ (zeroExtension ell Γ hΓ W hsep f y) ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ q, Φ (f q) ∂ThinPartFermiMetricVolume.metricVolume ell := by
  have hF := zeroExtension_continuous ell Γ hΓ W hsep f hf hc hs
  have hG := hΦ.comp hF
  have he := collar_integral ell Γ hell h ha hΓ W hsep
    (fun y => Φ (zeroExtension ell Γ hΓ W hsep f y)) hG.aestronglyMeasurable
  have ho : ∀ y, y ∉ Set.range (collarMap ell Γ hΓ W) →
      Φ (zeroExtension ell Γ hΓ W hsep f y) = 0 := by
    intro y hy
    rw [zeroExtension_outside ell Γ hΓ W hsep f y hy,hΦ0]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero ho] at he
  rw [← he]
  have hp : (∫ q in strip ell W, Φ (zeroExtension ell Γ hΓ W hsep f (ambientMap ell Γ hΓ q))
      ∂ThinPartFermiMetricVolume.metricVolume ell) =
      ∫ q in strip ell W, Φ (f q) ∂ThinPartFermiMetricVolume.metricVolume ell := by
    apply setIntegral_congr_fun (strip_open ell W).measurableSet
    intro q hq
    change Φ (zeroExtension ell Γ hΓ W hsep f (ambientMap ell Γ hΓ q)) = Φ (f q)
    exact congrArg Φ (zeroExtension_pullback ell Γ hΓ W hsep f q hq)
  rw [hp]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  have hz : f q = 0 := by
    by_contra hn
    exact hq (hs (subset_tsupport f hn))
  rw [hz,hΦ0]

/-- Actual continuous compact scalar extensions are integrable for the constructed ambient volume. -/
theorem zeroExtension_integrable [T2Space (Ambient Γ)] (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (f : Space ell → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ strip ell W) :
    Integrable (zeroExtension ell Γ hΓ W hsep f) (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := ThinPartAmbientVolume.metricVolume_locallyFinite Γ h ha
  exact (zeroExtension_continuous ell Γ hΓ W hsep f hf hc hs).integrable_of_hasCompactSupport
    (zeroExtension_compact ell Γ hΓ W hsep f hc hs)

/-- Square integrability uses local finiteness and the actual compact support, not finite total area. -/
theorem zeroExtension_memLp [T2Space (Ambient Γ)] (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (hΓ : periodGroup ell ≤ Γ) (W : ℝ) (hsep : Separated ell Γ W)
    (f : Space ell → ℝ) (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ strip ell W) :
    MemLp (zeroExtension ell Γ hΓ W hsep f) 2 (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := ThinPartAmbientVolume.metricVolume_locallyFinite Γ h ha
  have hF := zeroExtension_continuous ell Γ hΓ W hsep f hf hc hs
  have hK := zeroExtension_compact ell Γ hΓ W hsep f hc hs
  apply (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).2
  have hc2 : Continuous (fun y => zeroExtension ell Γ hΓ W hsep f y^2) := by fun_prop
  have hk2 : HasCompactSupport (fun y => zeroExtension ell Γ hΓ W hsep f y^2) := by
    simpa only [Function.comp_def] using hK.comp_left (g := fun r : ℝ => r^2) (by norm_num)
  exact hc2.integrable_of_hasCompactSupport hk2

/-- Literal collar trial mass is now an actual global ambient metric-volume integral. -/
theorem trial_extension_mass [T2Space (Ambient Γ)] (hell : 0 < ell)
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ)
    (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    (∫ y, zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) y^2
      ∂ThinPartAmbientVolume.metricVolume Γ h) = ell*w := by
  rw [zeroExtension_integral ell Γ hell h ha hΓ W hsep _
    (trial_continuous ell (NeZero.ne ell) w hw) (trial_compact ell w)
    (trial_tsupport_inside ell w W hwW) (fun r : ℝ => r^2) (by fun_prop) (by norm_num)]
  exact ThinPartFermiMetricVolume.trial_mass ell w hell hw

/-- Literal first moment is transported with its full actual one-dimensional normalization. -/
theorem trial_extension_moment [T2Space (Ambient Γ)] (hell : 0 < ell)
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ)
    (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    (∫ y, zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) y
      ∂ThinPartAmbientVolume.metricVolume Γ h) =
      ∫ r in -w..w, ell*ThinPartCollarIntegrals.psi w r*Real.cosh r := by
  have he := zeroExtension_integral ell Γ hell h ha hΓ W hsep _
    (trial_continuous ell (NeZero.ne ell) w hw) (trial_compact ell w)
    (trial_tsupport_inside ell w W hwW) (fun r : ℝ => r) continuous_id rfl
  exact he.trans (ThinPartFermiMetricVolume.trial_moment ell w hell hw)

/-- Positive actual mass proves that the ambient scalar extension is nonzero in L2. -/
theorem trial_extension_not_ae_zero [T2Space (Ambient Γ)] (hell : 0 < ell)
    (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (hΓ : periodGroup ell ≤ Γ)
    (W : ℝ) (hsep : Separated ell Γ W) (w : ℝ) (hw : 0 < w) (hwW : w < W) :
    ¬ zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) =ᵐ[ThinPartAmbientVolume.metricVolume Γ h] 0 := by
  intro hz
  have hh := integral_congr_ae (hz.mono (fun y hy => show
    zeroExtension ell Γ hΓ W hsep (trial ell (NeZero.ne ell) w) y^2 = (0 : ℝ) by rw [hy]; norm_num))
  rw [trial_extension_mass ell Γ hell h ha hΓ W hsep w hw hwW] at hh
  have hm : ell*w = 0 := by simpa using hh
  exact (ne_of_gt (mul_pos hell hw)) hm

/-- The genuine cyclic action discharges every action/separation input in the collar volume law. -/
theorem cyclic_collar_measurePreserving (hell : 0 < ell) (W : ℝ) :
    MeasurePreserving (ambientMap ell (periodGroup ell) le_rfl)
      ((ThinPartFermiMetricVolume.metricVolume ell).restrict (strip ell W))
      ((ThinPartAmbientVolume.metricVolume (periodGroup ell) (cyclic_localDisjoint ell)).restrict
        (Set.range (collarMap ell (periodGroup ell) le_rfl W))) :=
  collar_measurePreserving ell (periodGroup ell) hell (cyclic_localDisjoint ell)
    (cyclic_analytic ell) le_rfl W (cyclic_separated ell W)

/-- Concrete nonzero ambient scalar model with mass one and no assumed volume transport. -/
theorem genuine_cyclic_trial_mass :
    letI : NeZero (1 : ℝ) := ⟨one_ne_zero⟩
    letI := cyclicHausdorff (1 : ℝ)
    (∫ y, zeroExtension 1 (periodGroup 1) le_rfl 2 (cyclic_separated 1 2)
      (trial 1 one_ne_zero 1) y^2
      ∂ThinPartAmbientVolume.metricVolume (periodGroup 1) (cyclic_localDisjoint 1)) = 1 := by
  letI : NeZero (1 : ℝ) := ⟨one_ne_zero⟩
  letI := cyclicHausdorff (1 : ℝ)
  simpa using trial_extension_mass 1 (periodGroup 1) zero_lt_one (cyclic_localDisjoint 1)
    (cyclic_analytic 1) le_rfl 2 (cyclic_separated 1 2) 1 zero_lt_one (by norm_num)

end Bolza.ThinPartCollarVolume
