/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientOperator

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientChartTests
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientDivergence
local notation "P" => 𝓘(ℝ,Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)

/-- Extend a compact coordinate field through one actual inverse branch, then by zero. -/
def chartField (z : ℍ) (V : Plane → Plane) (q : Ambient Γ) : Plane := by
  letI := chartedSpace Γ h
  exact (localChart Γ h z).source.indicator
    (fun x => mfderiv P P (projection Γ) (localChart Γ h z x) (V (localChart Γ h z x))) q

theorem chartField_source (z : ℍ) (V : Plane → Plane) (q : Ambient Γ)
    (hq : q ∈ (localChart Γ h z).source) :
    letI := chartedSpace Γ h
    chartField Γ h z V q = mfderiv P P (projection Γ) (localChart Γ h z q) (V (localChart Γ h z q)) := by
  letI := chartedSpace Γ h
  exact indicator_of_mem hq _

theorem chartField_support (z : ℍ) (V : Plane → Plane) :
    Function.support (chartField Γ h z V) ⊆ (localChart Γ h z).symm '' tsupport V := by
  letI := chartedSpace Γ h
  intro q hq
  have hs : q ∈ (localChart Γ h z).source := by
    by_contra hn
    exact hq (indicator_of_notMem hn _)
  refine ⟨localChart Γ h z q,subset_tsupport V ?_,(localChart Γ h z).left_inv hs⟩
  intro hv
  apply hq
  rw [chartField_source Γ h z V q hs,hv,map_zero]

theorem chartField_tsupport (z : ℍ) (V : Plane → Plane) (hc : HasCompactSupport V) :
    tsupport (chartField Γ h z V) ⊆ (localChart Γ h z).symm '' tsupport V := by
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  exact closure_minimal (chartField_support Γ h z V)
    (hc.image (ThinPartAmbientVolume.inverseChart_continuous Γ h z)).isClosed

theorem chartField_compact (z : ℍ) (V : Plane → Plane) (hc : HasCompactSupport V) :
    HasCompactSupport (chartField Γ h z V) := by
  letI := ThinPartAmbientLocalTests.ambient_t2 Γ h
  exact (hc.image (ThinPartAmbientVolume.inverseChart_continuous Γ h z)).of_isClosed_subset
    (isClosed_tsupport _) (chartField_tsupport Γ h z V hc)

theorem chartField_inside (z : ℍ) (V : Plane → Plane) (hc : HasCompactSupport V)
    (hs : tsupport V ⊆ (localChart Γ h z).target) :
    tsupport (chartField Γ h z V) ⊆ (localChart Γ h z).source := by
  rintro q hq
  obtain ⟨p,hp,rfl⟩ := chartField_tsupport Γ h z V hc hq
  exact (localChart Γ h z).map_target (hs hp)

/-- Smoothness concerns the actual tangent section, not the raw fiber carrier topology. -/
theorem chartField_regular (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) (hs : tsupport V ⊆ (localChart Γ h z).target) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    ContMDiff P (P).tangent 1 (fun q => (⟨q,chartField Γ h z V q⟩ : TangentBundle P (Ambient Γ))) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  have hi : ContMDiff P (P).tangent 1 (fun p : Plane => (⟨p,V p⟩ : TangentBundle P Plane)) := by
    intro p
    rw [contMDiffAt_section_iff]
    simpa only [trivializationAt_model_space_apply] using hV.contMDiff p
  have ht : ContMDiff (P).tangent (P).tangent 1 (tangentMap P P (projection Γ)) :=
    (ThinPartAmbientDivergence.projection_analytic Γ h ha).contMDiff_tangentMap (by simp)
  intro q
  by_cases hq : q ∈ tsupport (chartField Γ h z V)
  · have hqs := chartField_inside Γ h z V hc hs hq
    have he : ContMDiffAt P P 1 (localChart Γ h z) q := (chart_analytic Γ h ha z q hqs).of_le (by simp)
    have hh := (ht (⟨localChart Γ h z q,V (localChart Γ h z q)⟩ : TangentBundle P Plane)).comp q
      ((hi (localChart Γ h z q)).comp q he)
    apply hh.congr_of_eventuallyEq
    filter_upwards [(localChart Γ h z).open_source.mem_nhds hqs] with x hx
    have hp : projection Γ (localChart Γ h z x) = x :=
      (localChart_symm Γ h z _).symm.trans ((localChart Γ h z).left_inv hx)
    change (⟨x,chartField Γ h z V x⟩ : TangentBundle P (Ambient Γ)) =
      ⟨projection Γ (localChart Γ h z x),mfderiv P P (projection Γ) (localChart Γ h z x) (V (localChart Γ h z x))⟩
    rw [chartField_source Γ h z V x hx,hp]
  · have hzero : ContMDiff P (P).tangent 1 (zeroSection Plane (TangentSpace P : Ambient Γ → Type)) :=
      contMDiff_zeroSection ℝ (TangentSpace P : Ambient Γ → Type)
    apply (hzero q).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hq] with x hx
    change (⟨x,chartField Γ h z V x⟩ : TangentBundle P (Ambient Γ)) = ⟨x,0⟩
    simp only [hx,Pi.zero_apply]

/-- Every genuine compact coordinate field inside the open target is an ambient test. -/
def chartTest (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) (hs : tsupport V ⊆ (localChart Γ h z).target) :
    ThinPartAmbientWeakTests.TestField Γ h ha where
  field := chartField Γ h z V
  regular := chartField_regular Γ h ha z V hV hc hs
  compact := chartField_compact Γ h z V hc

/-- The actual projection pullback recovers the prescribed field throughout that chart. -/
theorem chartTest_pullback (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) (hs : tsupport V ⊆ (localChart Γ h z).target)
    (p : Plane) (hp : p ∈ (localChart Γ h z).target) :
    testField Γ h (chartTest Γ h ha z V hV hc hs).field p = V p := by
  letI := chartedSpace Γ h
  apply (projection_tangent_bijective Γ h ha p).1
  rw [testField_forward Γ h ha]
  change chartField Γ h z V (projection Γ p) = _
  have hq : projection Γ p ∈ (localChart Γ h z).source := by
    have he : (localChart Γ h z).symm p = projection Γ p := localChart_symm Γ h z p
    rw [← he]
    exact (localChart Γ h z).map_target hp
  rw [chartField_source Γ h z V _ hq]
  have he : localChart Γ h z (projection Γ p) = p := by
    have he : (localChart Γ h z).symm p = projection Γ p := localChart_symm Γ h z p
    rw [← he]
    exact (localChart Γ h z).right_inv hp
  rw [he]

theorem chartTest_divergence (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) (hs : tsupport V ⊆ (localChart Γ h z).target)
    (p : Plane) (hp : p ∈ (localChart Γ h z).target) :
    divergence Γ h (chartTest Γ h ha z V hV hc hs).field (projection Γ p) =
      ThinPartWeightedDivergence.weightedDivergence (fun q => Real.cosh q.1) V p := by
  rw [divergence_projection Γ h ha _ (chartTest Γ h ha z V hV hc hs).regular]
  apply ThinPartAmbientStokes.weighted_congr_local
  filter_upwards [(localChart Γ h z).open_target.mem_nhds hp] with q hq
  exact chartTest_pullback Γ h ha z V hV hc hs q hq

/-- Divide literal coordinate flux by the positive Gram density. -/
def densityFlux (V : Plane → Plane) (p : Plane) : Plane := (Real.cosh p.1)⁻¹ • V p

theorem densityFlux_C1 (V : Plane → Plane) (hV : ContDiff ℝ 1 V) :
    ContDiff ℝ 1 (densityFlux V) :=
  ((Real.contDiff_cosh.comp contDiff_fst).inv (fun p => ne_of_gt (Real.cosh_pos p.1))).smul hV

theorem densityFlux_support (V : Plane → Plane) : tsupport (densityFlux V) ⊆ tsupport V := by
  apply closure_mono
  intro p hp hv
  exact hp (by simp only [densityFlux,hv,smul_zero])

theorem densityFlux_compact (V : Plane → Plane) (hc : HasCompactSupport V) :
    HasCompactSupport (densityFlux V) := hc.of_isClosed_subset (isClosed_tsupport _) (densityFlux_support V)

theorem densityFlux_divergence (V : Plane → Plane) (p : Plane) :
    ThinPartWeightedDivergence.weightedDivergence (fun q => Real.cosh q.1) (densityFlux V) p =
      ThinPartWeightedDivergence.divergence V p / Real.cosh p.1 := by
  have he : (fun q : Plane => Real.cosh q.1 • densityFlux V q) = V := by
    funext q
    simp [densityFlux,smul_smul,ne_of_gt (Real.cosh_pos q.1)]
  rw [ThinPartWeightedDivergence.weightedDivergence,he]

/-- Literal normalized compact flux, with all ambient test obligations derived. -/
def fluxTest (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) (hs : tsupport V ⊆ (localChart Γ h z).target) :
    ThinPartAmbientWeakTests.TestField Γ h ha :=
  chartTest Γ h ha z (densityFlux V) (densityFlux_C1 V hV) (densityFlux_compact V hc)
    ((densityFlux_support V).trans hs)

theorem fluxTest_divergence (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V)
    (hc : HasCompactSupport V) (hs : tsupport V ⊆ (localChart Γ h z).target)
    (p : Plane) (hp : p ∈ (localChart Γ h z).target) :
    divergence Γ h (fluxTest Γ h ha z V hV hc hs).field (projection Γ p) =
      ThinPartWeightedDivergence.divergence V p / Real.cosh p.1 :=
  (chartTest_divergence Γ h ha z (densityFlux V) (densityFlux_C1 V hV)
    (densityFlux_compact V hc) ((densityFlux_support V).trans hs) p hp).trans (densityFlux_divergence V p)

/-- Coordinate divergence has no support outside the original field's closed support. -/
theorem planar_divergence_support (V : Plane → Plane) :
    Function.support (ThinPartWeightedDivergence.divergence V) ⊆ tsupport V := by
  intro p hp
  by_contra hn
  have hz := ThinPartAmbientWeakTests.weighted_zero_local (fun _ => 1) V p
    (notMem_tsupport_iff_eventuallyEq.mp hn)
  exact hp (by simpa only [ThinPartWeightedDivergence.weightedDivergence,one_smul,div_one] using hz)

theorem coordinateVolume_weighted : ThinPartAmbientVolume.coordinateVolume =
    ThinPartWeightedDivergence.weightedArea (fun p : Plane => Real.cosh p.1) := by
  rw [ThinPartAmbientVolume.coordinateVolume_eq,← ThinPartWeightedDivergence.fermi_area 1]
  congr 1
  funext p
  exact one_mul _

theorem coordinate_integrable_iff (f : Plane → ℝ) :
    Integrable f ThinPartAmbientVolume.coordinateVolume ↔
      Integrable (fun p => Real.cosh p.1*f p) := by
  rw [coordinateVolume_weighted,ThinPartWeightedDivergence.weightedArea]
  simpa only [ENNReal.toReal_ofReal (Real.cosh_pos _).le,smul_eq_mul] using
    (integrable_withDensity_iff_integrable_smul'
      (show Measurable (fun p : Plane => ENNReal.ofReal (Real.cosh p.1)) by fun_prop)
      (ae_of_all volume (fun p => ENNReal.ofReal_lt_top)) (g := f))

include ha in
/-- Every actual L2 scalar has an actual Euclidean L2 pullback on each full open target. -/
theorem chart_memLp (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    MemLp (fun p => f (projection Γ p)) 2 (volume.restrict (localChart Γ h z).target) := by
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
  have hf := (ThinPartAmbientVolume.chart_memLp_iff Γ h ha z f 2
    (Lp.memLp f).aestronglyMeasurable.restrict).mpr ((Lp.memLp f).restrict _)
  rw [he] at hf
  exact MemLp.mono_measure (Measure.restrict_mono_measure ThinPartAmbientVolume.coordinateVolume_ge_volume _) hf

include ha in
/-- The actual scalar pullback is locally L1 on the open target, as required for local distributions. -/
theorem chart_locallyIntegrable (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    LocallyIntegrableOn (fun p => f (projection Γ p)) (localChart Γ h z).target volume :=
  locallyIntegrableOn_of_locallyIntegrable_restrict
    ((chart_memLp Γ h ha z f).locallyIntegrable (by norm_num))

include ha in
/-- Ordinary Euclidean flux products are integrable, derived from actual ambient L2 test loads. -/
theorem chart_flux_integrable (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    (hs : tsupport V ⊆ (localChart Γ h z).target) :
    Integrable (fun p => f (projection Γ p)*ThinPartWeightedDivergence.divergence V p) := by
  let X := fluxTest Γ h ha z V hV hc hs
  let F : Plane → ℝ := fun p => f (projection Γ p)*(ThinPartWeightedDivergence.divergence V p/Real.cosh p.1)
  have hi : Integrable (fun q => f q*divergence Γ h X.field q) (ThinPartAmbientVolume.metricVolume Γ h) :=
    (Lp.memLp f).integrable_mul (ThinPartAmbientWeakTests.divergence_memLp Γ h ha X)
  have ht := (ThinPartAmbientVolume.chart_integrable_iff Γ h ha z _ hi.aestronglyMeasurable.restrict).mpr hi.restrict
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
  rw [he] at ht
  have hF : Integrable F (ThinPartAmbientVolume.coordinateVolume.restrict (localChart Γ h z).target) := by
    apply ht.congr
    filter_upwards [ae_restrict_mem (localChart Γ h z).open_target.measurableSet] with p hp
    exact congrArg (fun t : ℝ => f (projection Γ p)*t) (fluxTest_divergence Γ h ha z V hV hc hs p hp)
  have hz (p : Plane) (hp : p ∉ (localChart Γ h z).target) : F p = 0 := by
    have hd : ThinPartWeightedDivergence.divergence V p = 0 := by
      by_contra hn
      exact hp (hs (planar_divergence_support V hn))
    simp [F,hd]
  have hiF : Integrable F ThinPartAmbientVolume.coordinateVolume := by
    have hh := (integrable_indicator_iff (localChart Γ h z).open_target.measurableSet).mpr hF
    have heq : (localChart Γ h z).target.indicator F = F := by
      funext p
      by_cases hp : p ∈ (localChart Γ h z).target
      · exact indicator_of_mem hp _
      · rw [indicator_of_notMem hp,hz p hp]
    rwa [heq] at hh
  have hh := (coordinate_integrable_iff F).mp hiF
  apply hh.congr
  filter_upwards with p
  dsimp [F]
  field_simp [ne_of_gt (Real.cosh_pos p.1)]

/-- Exact unweighted coordinate flux integral equals the constructed ambient test integral. -/
theorem chart_flux_integral (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h)
    (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    (hs : tsupport V ⊆ (localChart Γ h z).target) :
    (∫ p, f (projection Γ p)*ThinPartWeightedDivergence.divergence V p) =
      ∫ q, f q*divergence Γ h (fluxTest Γ h ha z V hV hc hs).field q
        ∂ThinPartAmbientVolume.metricVolume Γ h := by
  let X := fluxTest Γ h ha z V hV hc hs
  let F : Plane → ℝ := fun p => f (projection Γ p)*(ThinPartWeightedDivergence.divergence V p/Real.cosh p.1)
  have hi : Integrable (fun q => f q*divergence Γ h X.field q) (ThinPartAmbientVolume.metricVolume Γ h) :=
    (Lp.memLp f).integrable_mul (ThinPartAmbientWeakTests.divergence_memLp Γ h ha X)
  have hout (q : Ambient Γ) (hq : q ∉ (localChart Γ h z).source) : f q*divergence Γ h X.field q = 0 := by
    have hd : divergence Γ h X.field q = 0 := by
      by_contra hn
      exact hq (chartField_inside Γ h z (densityFlux V) (densityFlux_compact V hc)
        ((densityFlux_support V).trans hs) (ThinPartAmbientWeakTests.divergence_support Γ h ha X.field X.regular hn))
    rw [hd,mul_zero]
  have hz (p : Plane) (hp : p ∉ (localChart Γ h z).target) : F p = 0 := by
    have hd : ThinPartWeightedDivergence.divergence V p = 0 := by
      by_contra hn
      exact hp (hs (planar_divergence_support V hn))
    simp [F,hd]
  have hchart := ThinPartAmbientVolume.chart_integral Γ h ha z _ hi.aestronglyMeasurable.restrict
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
  rw [he] at hchart
  calc
    _ = ∫ p, F p ∂ThinPartAmbientVolume.coordinateVolume := by
      rw [coordinateVolume_weighted,ThinPartWeightedDivergence.weighted_integral _ (by fun_prop) (fun p => (Real.cosh_pos p.1).le)]
      apply integral_congr_ae
      filter_upwards with p
      dsimp [F]
      field_simp [ne_of_gt (Real.cosh_pos p.1)]
    _ = ∫ p in (localChart Γ h z).target, F p ∂ThinPartAmbientVolume.coordinateVolume :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero hz).symm
    _ = ∫ p in (localChart Γ h z).target, f (projection Γ p)*divergence Γ h X.field (projection Γ p)
        ∂ThinPartAmbientVolume.coordinateVolume := by
      apply setIntegral_congr_fun (localChart Γ h z).open_target.measurableSet
      intro p hp
      exact (congrArg (fun t : ℝ => f (projection Γ p)*t) (fluxTest_divergence Γ h ha z V hV hc hs p hp)).symm
    _ = ∫ q in (localChart Γ h z).source, f q*divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h := hchart
    _ = _ := setIntegral_eq_integral_of_forall_compl_eq_zero hout

open ThinPartAmbientScalarH1
variable (C : ThinPartAmbientL2.Cover Γ h)

/-- Vanishing of the actual selected weak gradient annihilates every actual compact test divergence. -/
theorem zero_gradient_divergence (u : ScalarH1 C ha)
    (hu : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = 0)
    (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    (∫ q, value C ha u q*divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let t := (scalarH1Equiv C ha).symm u
  have hw := (ThinPartAmbientWeakGraph.weakGraph_iff_manifold C ha (t : ThinPartAmbientWeakGraph.State Γ h)).mp t.property X
  change (∫ q, (ThinPartAmbientWeakGraph.valueMap C ha t) q*divergence Γ h X.field q
    ∂ThinPartAmbientVolume.metricVolume Γ h) = _ at hw
  rw [value_graph] at hw
  change (∫ q, value C ha u q*divergence Γ h X.field q ∂ThinPartAmbientVolume.metricVolume Γ h) =
    -(∫ q, @inner ℝ (TangentSpace P q) _ (gradient C ha u q) (X.field q) ∂ThinPartAmbientVolume.metricVolume Γ h) at hw
  have hz : (∫ q, @inner ℝ (TangentSpace P q) _ (gradient C ha u q) (X.field q)
      ∂ThinPartAmbientVolume.metricVolume Γ h) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hu] with q hq
    simp only [hq,inner_zero_left,Pi.zero_apply]
  rw [hz,neg_zero] at hw
  exact hw

/-- The right side of the full chart weak identity is also an actual integrable geometric pairing. -/
theorem chart_gradient_flux_integrable (u : ScalarH1 C ha)
    (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    (hs : tsupport V ⊆ (localChart Γ h z).target) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    Integrable (fun q => @inner ℝ (TangentSpace P q) _ (gradient C ha u q)
      ((fluxTest Γ h ha z V hV hc hs).field q)) (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact ThinPartAmbientWeakGraph.pairing_integrable C ha ((scalarH1Equiv C ha).symm u)
    (fluxTest Γ h ha z V hV hc hs)

/-- Full H1 weak transport for every coordinate flux; zero gradient is not required. -/
theorem chart_weak_flux (u : ScalarH1 C ha)
    (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    (hs : tsupport V ⊆ (localChart Γ h z).target) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    (∫ p, value C ha u (projection Γ p)*ThinPartWeightedDivergence.divergence V p) =
      -(∫ q, @inner ℝ (TangentSpace P q) _ (gradient C ha u q)
        ((fluxTest Γ h ha z V hV hc hs).field q) ∂ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [chart_flux_integral Γ h ha z (value C ha u) V hV hc hs]
  let t := (scalarH1Equiv C ha).symm u
  have hw := (ThinPartAmbientWeakGraph.weakGraph_iff_manifold C ha (t : ThinPartAmbientWeakGraph.State Γ h)).mp t.property
    (fluxTest Γ h ha z V hV hc hs)
  change (∫ q, (ThinPartAmbientWeakGraph.valueMap C ha t) q*divergence Γ h (fluxTest Γ h ha z V hV hc hs).field q
    ∂ThinPartAmbientVolume.metricVolume Γ h) = _ at hw
  rw [value_graph] at hw
  exact hw

/-- Zero actual gradient gives all compact Euclidean flux tests on every genuine open target. -/
theorem zero_gradient_flux (u : ScalarH1 C ha)
    (hu : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = 0)
    (z : ℍ) (V : Plane → Plane) (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V)
    (hs : tsupport V ⊆ (localChart Γ h z).target) :
    (∫ p, value C ha u (projection Γ p)*ThinPartWeightedDivergence.divergence V p) = 0 := by
  rw [chart_flux_integral Γ h ha z (value C ha u) V hV hc hs]
  exact zero_gradient_divergence Γ h ha C u hu _

/-- The literal constant-direction flux has divergence equal to the scalar directional derivative. -/
theorem directional_divergence (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (v p : Plane) :
    ThinPartWeightedDivergence.divergence (fun q => f q • v) p = fderiv ℝ f p v := by
  rw [ThinPartWeightedDivergence.divergence_smul f hf (fun _ => v) contDiff_const]
  simp [ThinPartWeightedDivergence.divergence,ThinPartWeightedDivergence.directional]

include ha in
/-- Every compact scalar directional test is an honest integrable Euclidean product. -/
theorem chart_directional_integrable (z : ℍ) (u : ThinPartAmbientWeakGraph.Scalar Γ h)
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (localChart Γ h z).target) (v : Plane) :
    Integrable (fun p => u (projection Γ p)*fderiv ℝ f p v) := by
  have hsV : tsupport (fun p => f p • v) ⊆ tsupport f := by
    apply closure_mono
    intro p hp hn
    exact hp (by simpa only [hn,zero_smul])
  have hi := chart_flux_integrable Γ h ha z u (fun p => f p • v) (hf.smul contDiff_const)
    (hc.smul_right) (hsV.trans hs)
  simpa only [directional_divergence f hf v] using hi

/-- Actual zero gradient implies every Euclidean distributional directional derivative vanishes locally. -/
theorem zero_gradient_directional (u : ScalarH1 C ha)
    (hu : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = 0)
    (z : ℍ) (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (localChart Γ h z).target) (v : Plane) :
    (∫ p, value C ha u (projection Γ p)*fderiv ℝ f p v) = 0 := by
  have hsV : tsupport (fun p => f p • v) ⊆ tsupport f := by
    apply closure_mono
    intro p hp hn
    exact hp (by simpa only [hn,zero_smul])
  have he := zero_gradient_flux Γ h ha C u hu z (fun p => f p • v) (hf.smul contDiff_const)
    (hc.smul_right) (hsV.trans hs)
  simpa only [directional_divergence f hf v] using he

/-- Exact zero energy is equivalent to vanishing of the selected actual geometric gradient. -/
theorem dirichlet_zero_iff_gradient (u : ScalarH1 C ha) :
    ThinPartAmbientResolvent.dirichlet C ha u u = 0 ↔
      ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, gradient C ha u q = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [ThinPartAmbientResolvent.dirichlet_self]
  have hi := (ThinPartAmbientWeakGraph.gradient_energy C ha ((scalarH1Equiv C ha).symm u)).1
  constructor
  · intro he
    have hz := (integral_eq_zero_iff_of_nonneg (fun q => sq_nonneg
      (@norm (TangentSpace P q) _ (gradient C ha u q))) hi).mp he
    filter_upwards [hz] with q hq
    have hn : @norm (TangentSpace P q) _ (gradient C ha u q) = 0 := sq_eq_zero_iff.mp hq
    exact (norm_eq_zero (E := TangentSpace P q)).mp hn
  · intro hz
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with q hq
    simp only [hq,norm_zero,zero_pow (by decide : 2 ≠ 0),Pi.zero_apply]

/-- The actual stronger operator kernel is exactly zero geometric energy of its derived H1 lift. -/
theorem laplace_zero_iff_gradient (u : ThinPartAmbientOperator.operatorDomain C ha) :
    ThinPartAmbientOperator.laplace C ha u = 0 ↔
      ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h,
        gradient C ha (ThinPartAmbientOperator.h1Lift C ha u) q = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  constructor
  · intro hu
    apply (dirichlet_zero_iff_gradient Γ h ha C _).mp
    rw [ThinPartAmbientOperator.laplace_weak,hu,inner_zero_left]
  · intro hu
    apply ThinPartAmbientSmoothScalar.value_annihilator Γ h ha C
    intro v
    rw [real_inner_comm,← ThinPartAmbientOperator.laplace_weak,ThinPartAmbientResolvent.dirichlet_integral]
    apply integral_eq_zero_of_ae
    filter_upwards [hu] with q hq
    simp only [hq,inner_zero_left,Pi.zero_apply]

/-- Actual operator-kernel values satisfy the local Euclidean weak equations on every chart. -/
theorem laplace_zero_directional (u : ThinPartAmbientOperator.operatorDomain C ha)
    (hu : ThinPartAmbientOperator.laplace C ha u = 0)
    (z : ℍ) (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ (localChart Γ h z).target) (v : Plane) :
    (∫ p, u.val (projection Γ p)*fderiv ℝ f p v) = 0 := by
  have he := zero_gradient_directional Γ h ha C (ThinPartAmbientOperator.h1Lift C ha u)
    ((laplace_zero_iff_gradient Γ h ha C u).mp hu) z f hf hc hs v
  rw [ThinPartAmbientOperator.h1Lift_value] at he
  exact he

/-- This test construction realizes every coordinate tangent at every target point. -/
theorem exists_chart_test (z : ℍ) (p v : Plane) (hp : p ∈ (localChart Γ h z).target) :
    ∃ X : ThinPartAmbientWeakTests.TestField Γ h ha,
      tsupport X.field ⊆ (localChart Γ h z).source ∧ testField Γ h X.field p = v := by
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := P) p).mem_iff.mp
    ((localChart Γ h z).open_target.mem_nhds hp)
  let V : Plane → Plane := fun q => b q • v
  have hV : ContDiff ℝ 1 V := by
    change ContDiff ℝ 1 (fun q => b q • v)
    exact ((contMDiff_iff_contDiff.mp b.contMDiff).of_le (by simp)).smul contDiff_const
  have hc : HasCompactSupport V := b.hasCompactSupport.smul_right
  have hs : tsupport V ⊆ (localChart Γ h z).target := by
    apply (closure_mono (show Function.support V ⊆ Function.support b from ?_)).trans hb
    intro q hq hn
    exact hq (by simp [V,hn])
  refine ⟨chartTest Γ h ha z V hV hc hs,chartField_inside Γ h z V hc hs,?_⟩
  rw [chartTest_pullback Γ h ha z V hV hc hs p hp]
  simp [V,b.eq_one]

/-- A genuine cyclic chart admits a nonzero test with actual radial coordinate value one. -/
theorem genuine_cyclic_chart_test :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    ∃ X : ThinPartAmbientWeakTests.TestField Γ h (cyclic_analytic 1), ∃ p : Plane,
      testField Γ h X.field p = (1,0) ∧ X.field (projection Γ p) ≠ 0 := by
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  let z := lift 1 (0,0)
  let p := localChart Γ h z (ambientProjection Γ z)
  have hp : p ∈ (localChart Γ h z).target := (localChart Γ h z).map_source (localChart_cover Γ h z)
  obtain ⟨X,hX,hv⟩ := exists_chart_test Γ h (cyclic_analytic 1) z p (1,0) hp
  refine ⟨X,p,hv,?_⟩
  intro hx
  have hz : testField Γ h X.field p = 0 := by
    letI := chartedSpace Γ h
    change (mfderiv P P (projection Γ) p).inverse (X.field (projection Γ p)) = 0
    rw [hx,map_zero]
  have hn := congrArg Prod.fst (hv.symm.trans hz)
  norm_num at hn

end Bolza.ThinPartAmbientChartTests
