/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientScalarH1
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientStokes
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open ThinPartAmbientDivergence
local notation "P" => 𝓘(ℝ, Plane)

/-- Weighted divergence depends only on the actual local field germ. -/
theorem weighted_congr_local (rho : Plane → ℝ) (V W : Plane → Plane) (p : Plane)
    (he : V =ᶠ[nhds p] W) :
    ThinPartWeightedDivergence.weightedDivergence rho V p =
      ThinPartWeightedDivergence.weightedDivergence rho W p := by
  have h1 : (fun z => (rho z • V z).1) =ᶠ[nhds p] (fun z => (rho z • W z).1) := by
    filter_upwards [he] with z hz
    rw [hz]
  have h2 : (fun z => (rho z • V z).2) =ᶠ[nhds p] (fun z => (rho z • W z).2) := by
    filter_upwards [he] with z hz
    rw [hz]
  unfold ThinPartWeightedDivergence.weightedDivergence ThinPartWeightedDivergence.divergence
  rw [h1.fderiv_eq,h2.fderiv_eq]

/-- The checked planar flux theorem gives the actual positive-density compact-field identity. -/
theorem weighted_compact_integral (rho : Plane → ℝ) (hr : ContDiff ℝ 1 rho)
    (hp : ∀ p, 0 < rho p) (V : Plane → Plane) (hV : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) :
    (∫ p, ThinPartWeightedDivergence.weightedDivergence rho V p
      ∂ThinPartWeightedDivergence.weightedArea rho) = 0 := by
  rw [ThinPartWeightedDivergence.weighted_integral rho hr.continuous (fun p => (hp p).le)]
  have he (p : Plane) : rho p * ThinPartWeightedDivergence.weightedDivergence rho V p =
      ThinPartWeightedDivergence.divergence (fun z => rho z • V z) p := by
    unfold ThinPartWeightedDivergence.weightedDivergence
    field_simp [ne_of_gt (hp p)]
  simp_rw [he]
  have hc' : HasCompactSupport (fun z => rho z • V z) := by
    change HasCompactSupport (rho • V)
    exact hc.smul_left
  exact ThinPartWeightedDivergence.compact_divergence_integral _ (hr.smul hV)
    (hc'.comp_left (g := Prod.fst) rfl) (hc'.comp_left (g := Prod.snd) rfl)

/-- Weighted coordinate divergence is additive for actual C1 fields. -/
theorem weighted_add (rho : Plane → ℝ) (hr : ContDiff ℝ 1 rho)
    (V W : Plane → Plane) (hV : ContDiff ℝ 1 V) (hW : ContDiff ℝ 1 W) (p : Plane) :
    ThinPartWeightedDivergence.weightedDivergence rho (fun q => V q+W q) p =
      ThinPartWeightedDivergence.weightedDivergence rho V p+
      ThinPartWeightedDivergence.weightedDivergence rho W p := by
  have h1 : (fun q => (rho q • (V q+W q)).1) =
      (fun q => (rho q • V q).1)+(fun q => (rho q • W q).1) := by funext q; simp [smul_add]
  have h2 : (fun q => (rho q • (V q+W q)).2) =
      (fun q => (rho q • V q).2)+(fun q => (rho q • W q).2) := by funext q; simp [smul_add]
  have hv1 := (contDiff_fst.comp (hr.smul hV)).differentiable (by simp) p
  have hv2 := (contDiff_snd.comp (hr.smul hV)).differentiable (by simp) p
  have hw1 := (contDiff_fst.comp (hr.smul hW)).differentiable (by simp) p
  have hw2 := (contDiff_snd.comp (hr.smul hW)).differentiable (by simp) p
  have ev1 : Prod.fst ∘ (rho • V) = (fun q => (rho q • V q).1) := by funext q; rfl
  have ev2 : Prod.snd ∘ (rho • V) = (fun q => (rho q • V q).2) := by funext q; rfl
  have ew1 : Prod.fst ∘ (rho • W) = (fun q => (rho q • W q).1) := by funext q; rfl
  have ew2 : Prod.snd ∘ (rho • W) = (fun q => (rho q • W q).2) := by funext q; rfl
  rw [ev1] at hv1
  rw [ev2] at hv2
  rw [ew1] at hw1
  rw [ew2] at hw2
  unfold ThinPartWeightedDivergence.weightedDivergence ThinPartWeightedDivergence.divergence
  rw [h1,h2,fderiv_add hv1 hw1,fderiv_add hv2 hw2]
  simp only [IsAddApply.add_apply]
  ring

/-- Finite coordinate assembly retains differentiability of every summand. -/
theorem weighted_sum {ι : Type*} (s : Finset ι) (rho : Plane → ℝ) (hr : ContDiff ℝ 1 rho)
    (V : ι → Plane → Plane) (hV : ∀ i ∈ s, ContDiff ℝ 1 (V i)) (p : Plane) :
    ThinPartWeightedDivergence.weightedDivergence rho (fun q => ∑ i ∈ s, V i q) p =
      ∑ i ∈ s, ThinPartWeightedDivergence.weightedDivergence rho (V i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ThinPartWeightedDivergence.weightedDivergence,ThinPartWeightedDivergence.divergence]
  | @insert i s hi ih =>
    have hVs : ContDiff ℝ 1 (fun q => ∑ j ∈ s, V j q) :=
      ContDiff.sum (fun j hj => hV j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert hi]
    rw [weighted_add rho hr (V i) _ (hV i (Finset.mem_insert_self i s)) hVs]
    rw [ih (fun j hj => hV j (Finset.mem_insert_of_mem hj))]

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)

/-- Isolate one actual chart branch of the genuine planar pullback. -/
def patchField (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha) : Plane → Plane :=
  (localChart Γ h z).target.indicator (testField Γ h X.field)

theorem patch_support (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    Function.support (patchField Γ h ha z X) ⊆ (localChart Γ h z) '' tsupport X.field := by
  letI := chartedSpace Γ h
  intro p hp
  have ht : p ∈ (localChart Γ h z).target := by
    by_contra hn
    apply hp
    exact indicator_of_notMem hn _
  have hx : X.field ((localChart Γ h z).symm p) ≠ 0 := by
    intro hz
    apply hp
    change (localChart Γ h z).target.indicator (testField Γ h X.field) p = 0
    rw [indicator_of_mem ht]
    have hz' : X.field (projection Γ p) = 0 := by simpa only [localChart_symm,projection] using hz
    change (mfderiv P P (projection Γ) p).inverse (X.field (projection Γ p)) = 0
    rw [hz',map_zero]
  exact ⟨(localChart Γ h z).symm p,subset_tsupport X.field hx,(localChart Γ h z).right_inv ht⟩

theorem chart_support_compact (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) :
    IsCompact ((localChart Γ h z) '' tsupport X.field) :=
  X.compact.image_of_continuousOn ((localChart Γ h z).continuousOn.mono hs)

theorem patch_tsupport (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) :
    tsupport (patchField Γ h ha z X) ⊆ (localChart Γ h z) '' tsupport X.field :=
  closure_minimal (patch_support Γ h ha z X) (chart_support_compact Γ h ha z X hs).isClosed

theorem patch_target (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) :
    tsupport (patchField Γ h ha z X) ⊆ (localChart Γ h z).target := by
  rintro p hp
  obtain ⟨q,hq,rfl⟩ := patch_tsupport Γ h ha z X hs hp
  exact (localChart Γ h z).map_source (hs hq)

theorem patch_eq_local (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha) (p : Plane)
    (hp : p ∈ (localChart Γ h z).target) :
    patchField Γ h ha z X =ᶠ[nhds p] testField Γ h X.field := by
  filter_upwards [(localChart Γ h z).open_target.mem_nhds hp] with v hv
  exact indicator_of_mem hv _

/-- The indicator is C1 because its entire closed support lies strictly inside the chart target. -/
theorem patch_C1 (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) : ContDiff ℝ 1 (patchField Γ h ha z X) := by
  apply contMDiff_iff_contDiff.mp
  apply contMDiff_of_tsupport
  intro p hp
  exact (testField_C1 Γ h ha X.field X.regular).contMDiff.contMDiffAt.congr_of_eventuallyEq
    (patch_eq_local Γ h ha z X p (patch_target Γ h ha z X hs hp))

theorem patch_compact (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) : HasCompactSupport (patchField Γ h ha z X) :=
  (chart_support_compact Γ h ha z X hs).of_isClosed_subset (isClosed_tsupport _) (patch_tsupport Γ h ha z X hs)

/-- Total divergence vanishes for an actual compact C1 test contained in one actual chart. -/
theorem chart_divergence_integral (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) :
    (∫ q, divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let rho : Plane → ℝ := fun p => Real.cosh p.1
  let V := patchField Γ h ha z X
  have hout (q : Ambient Γ) (hq : q ∉ (localChart Γ h z).source) : divergence Γ h X.field q = 0 := by
    by_contra hn
    exact hq (hs (ThinPartAmbientWeakTests.divergence_support Γ h ha X.field X.regular hn))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  rw [← ThinPartAmbientVolume.chart_integral Γ h ha z _
    ((ThinPartAmbientWeakTests.divergence_continuous Γ h ha X.field X.regular).aestronglyMeasurable)]
  have he (p : Plane) (hp : p ∈ (localChart Γ h z).target) :
      divergence Γ h X.field ((localChart Γ h z).symm p) =
        ThinPartWeightedDivergence.weightedDivergence rho V p := by
    have hc : (localChart Γ h z).symm p = projection Γ p := localChart_symm Γ h z p
    rw [hc,divergence_projection Γ h ha X.field X.regular]
    exact (weighted_congr_local rho V _ p (patch_eq_local Γ h ha z X p hp)).symm
  have hz (p : Plane) (hp : p ∉ (localChart Γ h z).target) :
      ThinPartWeightedDivergence.weightedDivergence rho V p = 0 := by
    apply ThinPartAmbientWeakTests.weighted_zero_local
    exact notMem_tsupport_iff_eventuallyEq.mp (fun hh => hp (patch_target Γ h ha z X hs hh))
  calc
    _ = ∫ p in (localChart Γ h z).target,
        ThinPartWeightedDivergence.weightedDivergence rho V p ∂ThinPartAmbientVolume.coordinateVolume := by
      apply setIntegral_congr_fun (localChart Γ h z).open_target.measurableSet he
    _ = ∫ p, ThinPartWeightedDivergence.weightedDivergence rho V p
        ∂ThinPartWeightedDivergence.weightedArea rho := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero hz]
      have hm : ThinPartAmbientVolume.coordinateVolume = ThinPartWeightedDivergence.weightedArea rho := by
        rw [ThinPartAmbientVolume.coordinateVolume_eq,← ThinPartWeightedDivergence.fermi_area 1]
        congr 1
        funext p
        exact one_mul _
      rw [hm]
    _ = 0 := weighted_compact_integral rho (by fun_prop) (fun p => Real.cosh_pos _)
      V (patch_C1 Γ h ha z X hs) (patch_compact Γ h ha z X hs)

/-- Finite sums of genuine compact C1 sections remain genuine compact tests. -/
def sumTest {ι : Type*} (s : Finset ι) (X : ι → ThinPartAmbientWeakTests.TestField Γ h ha) :
    ThinPartAmbientWeakTests.TestField Γ h ha := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  refine ⟨fun q => ∑ i ∈ s, (X i).field q, ?_, ?_⟩
  · exact ContMDiff.sum_section (fun i hi => (X i).regular)
  · have hc : HasCompactSupport (∑ i ∈ s, (X i).field) :=
      HasCompactSupport.finset_sum (fun i hi => (X i).compact)
    convert hc using 1
    funext q
    simp only [Finset.sum_apply]

/-- The actual derivative inverse is a continuous linear map, including on finite test sums. -/
theorem testField_sum {ι : Type*} (s : Finset ι) (X : ι → ThinPartAmbientWeakTests.TestField Γ h ha) :
    testField Γ h (sumTest Γ h ha s X).field = fun p => ∑ i ∈ s, testField Γ h (X i).field p := by
  letI := chartedSpace Γ h
  funext p
  change (mfderiv P P (projection Γ) p).inverse (∑ i ∈ s, (X i).field (projection Γ p)) = _
  rw [map_sum]
  rfl

/-- Intrinsic actual divergence is additive on finite sums of compact C1 tests. -/
theorem divergence_sum {ι : Type*} (s : Finset ι) (X : ι → ThinPartAmbientWeakTests.TestField Γ h ha)
    (q : Ambient Γ) : divergence Γ h (sumTest Γ h ha s X).field q =
      ∑ i ∈ s, divergence Γ h (X i).field q := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let p := inverse 1 q.out
  have hp : projection Γ p = q := by
    change ambientProjection Γ (lift 1 (inverse 1 q.out)) = q
    rw [inverse_right 1 one_ne_zero]
    exact Quotient.out_eq _
  rw [← hp,divergence_projection Γ h ha _ (sumTest Γ h ha s X).regular,testField_sum]
  rw [weighted_sum s _ (by fun_prop) _ (fun i hi => testField_C1 Γ h ha (X i).field (X i).regular)]
  apply Finset.sum_congr rfl
  intro i hi
  exact (divergence_projection Γ h ha (X i).field (X i).regular p).symm

/-- No boundary or finite total volume assumption: actual compact C1 tests have zero total divergence. -/
theorem divergence_integral (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    (∫ q, divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
  classical
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  letI := ThinPartAmbientLocalTests.ambient_sigmaCompact Γ h
  letI := ThinPartAmbientVolume.metricVolume_locallyFinite Γ h ha
  have hc : tsupport X.field ⊆ ⋃ q : Ambient Γ, (localChart Γ h q.out).source := by
    intro q hq
    exact mem_iUnion.mpr ⟨q,by
      have hh := localChart_cover Γ h q.out
      change Quotient.mk'' q.out ∈ (localChart Γ h q.out).source at hh
      simpa only [Quotient.out_eq] using hh⟩
  obtain ⟨t,ht⟩ := X.compact.elim_finite_subcover
    (fun q : Ambient Γ => (localChart Γ h q.out).source) (fun q => (localChart Γ h q.out).open_source) hc
  let U : t → Set (Ambient Γ) := fun i => (localChart Γ h i.val.out).source
  have hcover : tsupport X.field ⊆ ⋃ i, U i := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp (ht hq)
    obtain ⟨hit,hqi⟩ := mem_iUnion.mp hi
    exact mem_iUnion.mpr ⟨⟨i,hit⟩,hqi⟩
  obtain ⟨rho,hrho⟩ := SmoothPartitionOfUnity.exists_isSubordinate P (isClosed_tsupport X.field)
    U (fun i => (localChart Γ h i.val.out).open_source) hcover
  let Y : t → ThinPartAmbientWeakTests.TestField Γ h ha := fun i =>
    ThinPartAmbientLocalTests.scalarTest Γ h ha X (rho i) (rho i).contMDiff
  have hYs (i : t) : tsupport (Y i).field ⊆ (localChart Γ h i.val.out).source := by
    apply (closure_mono (show Function.support (Y i).field ⊆ Function.support (rho i) from ?_)).trans (hrho i)
    intro q hq
    by_contra hn
    apply hq
    change rho i q • X.field q = 0
    rw [show rho i q = 0 from not_ne_iff.mp hn,zero_smul]
  have hsum : (sumTest Γ h ha Finset.univ Y).field = X.field := by
    funext q
    change (∑ i : t, rho i q • X.field q) = X.field q
    rw [← Finset.sum_smul]
    by_cases hq : q ∈ tsupport X.field
    · have hr := rho.sum_eq_one hq
      rw [finsum_eq_sum_of_fintype] at hr
      rw [hr,one_smul]
    · rw [image_eq_zero_of_notMem_tsupport hq,smul_zero]
  rw [← hsum]
  simp_rw [divergence_sum]
  rw [integral_finsetSum _ (fun i hi =>
    (ThinPartAmbientWeakTests.divergence_continuous Γ h ha (Y i).field (Y i).regular).integrable_of_hasCompactSupport
      (ThinPartAmbientWeakTests.divergence_compact Γ h ha (Y i)))]
  apply Finset.sum_eq_zero
  intro i hi
  exact chart_divergence_integral Γ h ha i.val.out (Y i) (hYs i)

/-- The existing genuine compact cyclic test satisfies the actual total-volume formula. -/
theorem genuine_cyclic_flux :
    (∫ q, divergence (periodGroup 1) (cyclic_localDisjoint 1)
      (ThinPartAmbientWeakTests.cyclicTest 1).field q
      ∂ThinPartAmbientVolume.metricVolume (periodGroup 1) (cyclic_localDisjoint 1)) = 0 :=
  divergence_integral (periodGroup 1) (cyclic_localDisjoint 1) (cyclic_analytic 1)
    (ThinPartAmbientWeakTests.cyclicTest 1)

end Bolza.ThinPartAmbientStokes
