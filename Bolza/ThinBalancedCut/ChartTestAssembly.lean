/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinBalancedCut.GradientDescent
public import Bolza.ThinPartAmbientStokes

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Bolza.ThinBalancedCut.ChartTestAssembly

open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold Bundle InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartAmbientDivergence
open ThinPartAmbientStokes (patchField patch_C1 patch_compact patch_target patch_eq_local
  weighted_congr_local sumTest divergence_sum)
open ThinPartAmbientSmoothScalar (smoothGradient planarGradient_pair)
open ThinBalancedCut.GradientDescent (gradient_projection)
open ThinPartWeightedDivergence (weightedDivergence)
local notation "P" => 𝓘(ℝ, Plane)

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
local notation "μ" => ThinPartAmbientVolume.metricVolume Γ h
local notation "ν" => ThinPartAmbientVolume.coordinateVolume

/-- Transfer an a.e. property upstairs to the native volume, using its countable inverse charts. -/
theorem ae_of_projection (ha : AnalyticAction Γ) {property : Ambient Γ → Prop}
    (hm : MeasurableSet {q | property q}) (hp : ∀ᵐ p ∂ν, property (projection Γ p)) :
    ∀ᵐ q ∂μ, property q := by
  let C := ThinPartAmbientL2.canonicalCover Γ h
  have hcover : Measure.restrict μ (⋃ i, (localChart Γ h (C.point i).out).source) = μ := by
    rw [C.covers, Measure.restrict_univ]
  rw [← hcover, ae_restrict_iUnion_eq, eventually_iSup]
  intro i
  let z := (C.point i).out
  have hmp := ThinPartAmbientVolume.chart_measurePreserving Γ h ha z
  change ∀ᵐ q ∂(Measure.restrict μ (localChart Γ h z).source), property q
  rw [← hmp.map_eq, ae_map_iff hmp.aemeasurable hm]
  filter_upwards [ae_restrict_of_ae (s := (localChart Γ h z).target) hp] with p hp'
  rw [localChart_symm Γ h z p]
  exact hp'

variable (ha : AnalyticAction Γ)
local notation "Test" => ThinPartAmbientWeakTests.TestField Γ h ha

private theorem common_chart_pairing (f : Ambient Γ → ℝ) (X : Test) (p : Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    @inner ℝ (TangentSpace P (projection Γ p)) _ (smoothGradient Γ h f (projection Γ p))
      (X.field (projection Γ p)) = fderiv ℝ (f ∘ projection Γ) p (testField Γ h X.field p) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [ThinPartAmbientMetric.installed_inner, gradient_projection Γ h ha,
    ← testField_forward Γ h ha X.field p, projection_metric Γ h ha, planarGradient_pair]

/-- The literal weighted planar flux transfers to a single supported native test. -/
theorem chart_test_identity (f : Ambient Γ → ℝ) (z : ℍ) (X : Test)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    AEStronglyMeasurable (fun q => f q * divergence Γ h X.field q) μ →
    AEStronglyMeasurable
      (fun q => @inner ℝ (TangentSpace P q) _ (smoothGradient Γ h f q) (X.field q)) μ →
    (∀ Y : Plane → Plane, ContDiff ℝ 1 Y → HasCompactSupport Y →
      (∫ p, (f ∘ projection Γ) p * weightedDivergence (fun q => Real.cosh q.1) Y p ∂ν) =
        -(∫ p, fderiv ℝ (f ∘ projection Γ) p (Y p) ∂ν)) →
    (∫ q, f q * divergence Γ h X.field q ∂μ) =
      -(∫ q, @inner ℝ (TangentSpace P q) _ (smoothGradient Γ h f q) (X.field q) ∂μ) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hmeasL hmeasR hplane
  let ρ : Plane → ℝ := fun p => Real.cosh p.1
  let Y := patchField Γ h ha z X
  have houtL (q : Ambient Γ) (hq : q ∉ (localChart Γ h z).source) :
      f q * divergence Γ h X.field q = 0 := by
    have hd : divergence Γ h X.field q = 0 :=
      not_ne_iff.mp (fun hn =>
        hq (hs (ThinPartAmbientWeakTests.divergence_support Γ h ha X.field X.regular hn)))
    rw [hd, mul_zero]
  have houtR (q : Ambient Γ) (hq : q ∉ (localChart Γ h z).source) :
      @inner ℝ (TangentSpace P q) _ (smoothGradient Γ h f q) (X.field q) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (fun hp => hq (hs hp)), inner_zero_right]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero houtL,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero houtR,
    ← ThinPartAmbientVolume.chart_integral Γ h ha z _ hmeasL.restrict,
    ← ThinPartAmbientVolume.chart_integral Γ h ha z _ hmeasR.restrict]
  have hproj (p : Plane) : (localChart Γ h z).symm p = projection Γ p :=
    localChart_symm Γ h z p
  have hL (p : Plane) (hp : p ∈ (localChart Γ h z).target) :
      f ((localChart Γ h z).symm p) * divergence Γ h X.field ((localChart Γ h z).symm p) =
        (f ∘ projection Γ) p * weightedDivergence ρ Y p := by
    rw [hproj p, divergence_projection Γ h ha X.field X.regular p,
      weighted_congr_local ρ Y _ p (patch_eq_local Γ h ha z X p hp)] <;> rfl
  have hR (p : Plane) (hp : p ∈ (localChart Γ h z).target) :
      @inner ℝ (TangentSpace P ((localChart Γ h z).symm p)) _
          (smoothGradient Γ h f ((localChart Γ h z).symm p)) (X.field ((localChart Γ h z).symm p)) =
        fderiv ℝ (f ∘ projection Γ) p (Y p) := by
    rw [hproj p, common_chart_pairing Γ h ha f X p]
    rw [show Y p = testField Γ h X.field p from indicator_of_mem hp _]
  rw [setIntegral_congr_fun (localChart Γ h z).open_target.measurableSet hL,
    setIntegral_congr_fun (localChart Γ h z).open_target.measurableSet hR]
  have hz (p : Plane) (hp : p ∉ (localChart Γ h z).target) : p ∉ tsupport Y :=
    fun hz => hp (patch_target Γ h ha z X hs hz)
  have hzL (p : Plane) (hp : p ∉ (localChart Γ h z).target) :
      (f ∘ projection Γ) p * weightedDivergence ρ Y p = 0 := by
    rw [ThinPartAmbientWeakTests.weighted_zero_local ρ Y p
      (notMem_tsupport_iff_eventuallyEq.mp (hz p hp)), mul_zero]
  have hzR (p : Plane) (hp : p ∉ (localChart Γ h z).target) :
      fderiv ℝ (f ∘ projection Γ) p (Y p) = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (hz p hp), map_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hzL,
    setIntegral_eq_integral_of_forall_compl_eq_zero hzR]
  exact hplane Y (patch_C1 Γ h ha z X hs) (patch_compact Γ h ha z X hs)

/-- A finite smooth partition reduces all compact native C¹ tests to supported chart tests. -/
theorem all_test_identities (f : Ambient Γ → ℝ) (V : Ambient Γ → Plane) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∀ X : Test, Integrable (fun q => f q * divergence Γ h X.field q) μ) →
    (∀ X : Test, Integrable (fun q => @inner ℝ (TangentSpace P q) _ (V q) (X.field q)) μ) →
    (∀ (z : ℍ) (X : Test), tsupport X.field ⊆ (localChart Γ h z).source →
      (∫ q, f q * divergence Γ h X.field q ∂μ) =
        -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (X.field q) ∂μ)) →
    ∀ X : Test, (∫ q, f q * divergence Γ h X.field q ∂μ) =
      -(∫ q, @inner ℝ (TangentSpace P q) _ (V q) (X.field q) ∂μ) := by
  classical
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  letI := ThinPartAmbientLocalTests.ambient_sigmaCompact Γ h
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  intro hI hJ hlocal X
  let cover := ThinPartAmbientL2.canonicalCover Γ h
  have hc : tsupport X.field ⊆ ⋃ n, (localChart Γ h (cover.point n).out).source := by
    rw [cover.covers]
    exact subset_univ _
  obtain ⟨t, ht⟩ := X.compact.elim_finite_subcover
    (fun n => (localChart Γ h (cover.point n).out).source)
    (fun n => (localChart Γ h (cover.point n).out).open_source) hc
  let U : t → Set (Ambient Γ) := fun i => (localChart Γ h (cover.point i.val).out).source
  have hcover : tsupport X.field ⊆ ⋃ i, U i := by
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hq)
    obtain ⟨hit, hqi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i, hit⟩, hqi⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate P (isClosed_tsupport X.field)
    U (fun i => (localChart Γ h (cover.point i.val).out).open_source) hcover
  let Y : t → Test := fun i =>
    ThinPartAmbientLocalTests.scalarTest Γ h ha X (ρ i) (ρ i).contMDiff
  have hYs (i : t) : tsupport (Y i).field ⊆ U i := by
    apply (closure_mono (show Function.support (Y i).field ⊆ Function.support (ρ i) from ?_)).trans (hρ i)
    intro q hq
    by_contra hn
    apply hq
    change ρ i q • X.field q = 0
    rw [show ρ i q = 0 from not_ne_iff.mp hn, zero_smul]
  have hsum : (sumTest Γ h ha Finset.univ Y).field = X.field := by
    funext q
    change (∑ i : t, ρ i q • X.field q) = X.field q
    rw [← Finset.sum_smul]
    by_cases hq : q ∈ tsupport X.field
    · have hr := ρ.sum_eq_one hq
      rw [finsum_eq_sum_of_fintype] at hr
      rw [hr, one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hq, smul_zero]
  rw [← hsum]
  simp_rw [divergence_sum, Finset.mul_sum]
  have hsumR (q : Ambient Γ) :
      @inner ℝ (TangentSpace P q) _ (V q) ((sumTest Γ h ha Finset.univ Y).field q) =
      ∑ i : t, @inner ℝ (TangentSpace P q) _ (V q) ((Y i).field q) := by
    change @inner ℝ (TangentSpace P q) _ (V q) (∑ i : t, (Y i).field q) = _
    exact inner_sum _ _ _
  simp_rw [hsumR]
  rw [integral_finsetSum _ (fun i _ => hI (Y i)),
    integral_finsetSum _ (fun i _ => hJ (Y i)), ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact hlocal (cover.point i.val).out (Y i) (hYs i)

end Bolza.ThinBalancedCut.ChartTestAssembly
