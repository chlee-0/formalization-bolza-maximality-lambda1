/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartH1Cutoff

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartEuclideanH1
open Topology MeasureTheory Set Filter Bundle
open scoped UpperHalfPlane ENNReal ContDiff Manifold InnerProductSpace
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts ThinPartAmbientScalarH1
open ThinPartAmbientDivergence
local notation "P" => 𝓘(ℝ,Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)

/-- Extend a genuine inverse-chart scalar by zero outside its open target. -/
def scalarFunction (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) : Plane → ℝ :=
  (localChart Γ h z).target.indicator (fun p => f (projection Γ p))

include ha in
theorem scalarFunction_memLp (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    MemLp (scalarFunction Γ h z f) 2 volume :=
  (memLp_indicator_iff_restrict (localChart Γ h z).open_target.measurableSet.nullMeasurableSet).mpr
    (ThinPartAmbientChartTests.chart_memLp Γ h ha z f)

/-- The actual chart extraction takes values in ordinary Euclidean L2. -/
def scalar (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) : Lp ℝ 2 (volume : Measure Plane) :=
  (scalarFunction_memLp Γ h ha z f).toLp _

theorem scalar_ae (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    ∀ᵐ p, scalar Γ h ha z f p = scalarFunction Γ h z f p :=
  (scalarFunction_memLp Γ h ha z f).coeFn_toLp

include ha in
/-- Ordinary Euclidean chart mass is bounded by actual ambient Gram mass. -/
theorem scalar_norm (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    ‖scalar Γ h ha z f‖ ≤ ‖f‖ := by
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
  have hm := eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞))
    (Lp.aestronglyMeasurable f).restrict (ThinPartAmbientVolume.chart_measurePreserving Γ h ha z)
  rw [he] at hm
  have hb : eLpNorm (scalarFunction Γ h z f) 2 volume ≤
      eLpNorm (f : Ambient Γ → ℝ) 2 (ThinPartAmbientVolume.metricVolume Γ h) := by
    rw [scalarFunction,eLpNorm_indicator_eq_eLpNorm_restrict
      (localChart Γ h z).open_target.measurableSet.nullMeasurableSet]
    exact (eLpNorm_mono_measure _
      (Measure.restrict_mono_measure ThinPartAmbientVolume.coordinateVolume_ge_volume _)).trans
      (hm.trans_le (eLpNorm_mono_measure _ Measure.restrict_le_self))
  rw [scalar,Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_ne_top hb

include ha in
/-- Ambient a.e. identities pull back to Lebesgue a.e. identities inside the chart target. -/
theorem pull_ae (z : ℍ) {F : Ambient Γ → Prop}
    (hf : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, F q) :
    ∀ᵐ p ∂(volume : Measure Plane), p ∈ (localChart Γ h z).target → F (projection Γ p) := by
  have ht := (ThinPartAmbientVolume.chart_measurePreserving Γ h ha z).quasiMeasurePreserving.ae
    (ae_restrict_of_ae hf)
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
  rw [he] at ht
  exact (ae_restrict_iff' (localChart Γ h z).open_target.measurableSet).mp
    (ht.filter_mono (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_measure ThinPartAmbientVolume.coordinateVolume_ge_volume _)).ae_le)

/-- Chart extraction is an actual real linear map on ambient L2 classes. -/
def scalarLinear (z : ℍ) : ThinPartAmbientWeakGraph.Scalar Γ h →ₗ[ℝ] Lp ℝ 2 (volume : Measure Plane) where
  toFun := scalar Γ h ha z
  map_add' f g := by
    apply Lp.ext
    filter_upwards [scalar_ae Γ h ha z (f+g),scalar_ae Γ h ha z f,scalar_ae Γ h ha z g,
      Lp.coeFn_add (scalar Γ h ha z f) (scalar Γ h ha z g),
      pull_ae Γ h ha z (Lp.coeFn_add f g)] with p hp hf hg hs ht
    rw [hp,hs,Pi.add_apply,hf,hg]
    by_cases hx : p ∈ (localChart Γ h z).target
    · simpa only [scalarFunction,indicator_of_mem hx,Pi.add_apply] using ht hx
    · simp only [scalarFunction,indicator_of_notMem hx,zero_add]
  map_smul' a f := by
    apply Lp.ext
    filter_upwards [scalar_ae Γ h ha z (a • f),scalar_ae Γ h ha z f,
      Lp.coeFn_smul a (scalar Γ h ha z f),pull_ae Γ h ha z (Lp.coeFn_smul a f)] with p hp hf hs ht
    change scalar Γ h ha z (a • f) p = (a • scalar Γ h ha z f) p
    rw [hp,hs,Pi.smul_apply,hf]
    by_cases hx : p ∈ (localChart Γ h z).target
    · simpa only [scalarFunction,indicator_of_mem hx,Pi.smul_apply] using ht hx
    · simp only [scalarFunction,indicator_of_notMem hx,smul_zero]

/-- Actual chart extraction is a contraction into ordinary Euclidean L2. -/
def scalarCLM (z : ℍ) : ThinPartAmbientWeakGraph.Scalar Γ h →L[ℝ] Lp ℝ 2 (volume : Measure Plane) :=
  (scalarLinear Γ h ha z).mkContinuous 1 (by intro f; change ‖scalar Γ h ha z f‖ ≤ 1*‖f‖; simpa only [one_mul] using scalar_norm Γ h ha z f)

theorem scalarCLM_apply (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) :
    scalarCLM Γ h ha z f = scalar Γ h ha z f := rfl

/-- Ambient support localization becomes actual compact Euclidean support, up to null sets. -/
theorem scalar_support (z : ℍ) (f : ThinPartAmbientWeakGraph.Scalar Γ h) (K : Set (Ambient Γ))
    (hf : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, q ∉ K → f q = 0) :
    ∀ᵐ p, p ∉ (localChart Γ h z).target ∩ projection Γ ⁻¹' K → scalar Γ h ha z f p = 0 := by
  filter_upwards [scalar_ae Γ h ha z f,pull_ae Γ h ha z hf] with p hp ht hn
  rw [hp]
  by_cases hx : p ∈ (localChart Γ h z).target
  · rw [scalarFunction,indicator_of_mem hx]
    exact ht hx (fun hk => hn ⟨hx,hk⟩)
  · exact indicator_of_notMem hx _

/-- An actual compact ambient support strictly inside the chart has a compact forward image. -/
theorem support_image_compact (z : ℍ) (K : Set (Ambient Γ)) (hK : IsCompact K)
    (hs : K ⊆ (localChart Γ h z).source) :
    IsCompact ((localChart Γ h z) '' K) ∧
      (localChart Γ h z).target ∩ projection Γ ⁻¹' K = (localChart Γ h z) '' K := by
  refine ⟨hK.image_of_continuousOn ((localChart Γ h z).continuousOn.mono hs),?_⟩
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
  ext p
  constructor
  · rintro ⟨hp,hpk⟩
    refine ⟨projection Γ p,hpk,?_⟩
    rw [← he]
    exact (localChart Γ h z).right_inv hp
  · rintro ⟨q,hq,rfl⟩
    refine ⟨(localChart Γ h z).map_source (hs hq),?_⟩
    change projection Γ (localChart Γ h z q) ∈ K
    rw [← he,(localChart Γ h z).left_inv (hs hq)]
    exact hq

variable (C : ThinPartAmbientL2.Cover Γ h)

/-- Complete H1 chart values have a uniform Euclidean L2 bound. -/
theorem h1_scalar_norm (z : ℍ) (u : ScalarH1 C ha) :
    letI := scalarNormedGroup C ha
    ‖scalar Γ h ha z (value C ha u)‖ ≤ ‖u‖ := by
  letI := scalarNormedGroup C ha
  exact (scalar_norm Γ h ha z _).trans (value_bound C ha u)

/-- Pairing any actual H1 gradient with a compact C1 field is L2, not only L1. -/
def pairing (u : ScalarH1 C ha) (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    ThinPartAmbientWeakGraph.Scalar Γ h :=
  let t := ((scalarH1Equiv C ha).symm u : ThinPartAmbientWeakGraph.State Γ h)
  let b := ThinPartH1Cutoff.test_components_top Γ h ha C X
  ThinPartH1Cutoff.multiply Γ h (fun q => (C.components ha X.field q).1) b.1 (t 1) +
    ThinPartH1Cutoff.multiply Γ h (fun q => (C.components ha X.field q).2) b.2 (t 2)

/-- The constructed L2 load is the full installed geometric gradient pairing. -/
theorem pairing_ae (u : ScalarH1 C ha) (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, pairing Γ h ha C u X q =
      @inner ℝ (TangentSpace P q) _ (gradient C ha u q) (X.field q) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  let t := ((scalarH1Equiv C ha).symm u : ThinPartAmbientWeakGraph.State Γ h)
  let b := ThinPartH1Cutoff.test_components_top Γ h ha C X
  filter_upwards [Lp.coeFn_add
    (ThinPartH1Cutoff.multiply Γ h _ b.1 (t 1)) (ThinPartH1Cutoff.multiply Γ h _ b.2 (t 2)),
    ThinPartH1Cutoff.multiply_ae Γ h _ b.1 (t 1),ThinPartH1Cutoff.multiply_ae Γ h _ b.2 (t 2)] with q hq h1 h2
  change pairing Γ h ha C u X q = _
  change (ThinPartH1Cutoff.multiply Γ h _ b.1 (t 1)+ThinPartH1Cutoff.multiply Γ h _ b.2 (t 2)) q = _
  rw [hq,Pi.add_apply,h1,h2]
  rw [show gradient C ha u = ThinPartAmbientWeakGraph.gradientField C ha t from rfl,
    ThinPartAmbientWeakGraph.gradient_pairing]
  ring

/-- All actual weak chart fluxes have a constructed ambient L2 right-hand load. -/
theorem weak_flux_pairing (u : ScalarH1 C ha) (z : ℍ) (V : Plane → Plane)
    (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V) (hs : tsupport V ⊆ (localChart Γ h z).target) :
    (∫ p, value C ha u (projection Γ p)*ThinPartWeightedDivergence.divergence V p) =
      -(∫ q, pairing Γ h ha C u (ThinPartAmbientChartTests.fluxTest Γ h ha z V hV hc hs) q
        ∂ThinPartAmbientVolume.metricVolume Γ h) := by
  rw [ThinPartAmbientChartTests.chart_weak_flux Γ h ha C u z V hV hc hs]
  congr 1
  exact integral_congr_ae (Filter.EventuallyEq.symm (pairing_ae Γ h ha C u _))

/-- A fixed compact test gives a uniform H1-to-L2 pairing bound. -/
theorem pairing_bounded (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    letI := scalarNormedGroup C ha
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ScalarH1 C ha, ‖pairing Γ h ha C u X‖ ≤ B*‖u‖ := by
  letI := scalarNormedGroup C ha
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  obtain ⟨B,hB⟩ := (ThinPartAmbientWeakTests.normLoad_compact Γ h ha X).exists_bound_of_continuous
    (ThinPartAmbientWeakTests.normLoad_continuous Γ h ha X)
  have hb (q : Ambient Γ) : (C.components ha X.field q).1^2+(C.components ha X.field q).2^2 ≤ B^2 := by
    have hh := hB q
    change ‖@norm (TangentSpace P q) _ (X.field q)‖ ≤ B at hh
    rw [Real.norm_eq_abs,abs_of_nonneg (@norm_nonneg (TangentSpace P q) _ (X.field q))] at hh
    rw [← C.norm_sq ha X.field q]
    exact (sq_le_sq₀ (@norm_nonneg (TangentSpace P q) _ (X.field q))
      ((@norm_nonneg (TangentSpace P q) _ (X.field q)).trans hh)).mpr hh
  have h1 (q : Ambient Γ) : ‖(C.components ha X.field q).1‖ ≤ |B| := by
    rw [Real.norm_eq_abs]
    exact (sq_le_sq).mp (by nlinarith [hb q,sq_nonneg (C.components ha X.field q).2])
  have h2 (q : Ambient Γ) : ‖(C.components ha X.field q).2‖ ≤ |B| := by
    rw [Real.norm_eq_abs]
    exact (sq_le_sq).mp (by nlinarith [hb q,sq_nonneg (C.components ha X.field q).1])
  refine ⟨2*|B|,mul_nonneg (by norm_num) (abs_nonneg _),?_⟩
  intro u
  let t := ((scalarH1Equiv C ha).symm u : ThinPartAmbientWeakGraph.State Γ h)
  let b := ThinPartH1Cutoff.test_components_top Γ h ha C X
  have ht (i : Fin 3) : ‖t i‖ ≤ ‖u‖ := PiLp.norm_apply_le t i
  calc
    _ ≤ ‖ThinPartH1Cutoff.multiply Γ h _ b.1 (t 1)‖+
        ‖ThinPartH1Cutoff.multiply Γ h _ b.2 (t 2)‖ := norm_add_le _ _
    _ ≤ |B| *‖t 1‖+|B| *‖t 2‖ := add_le_add
      (ThinPartH1Cutoff.multiply_norm Γ h _ b.1 _ _ h1)
      (ThinPartH1Cutoff.multiply_norm Γ h _ b.2 _ _ h2)
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (ht 1) (abs_nonneg B),
      mul_le_mul_of_nonneg_left (ht 2) (abs_nonneg B)]

/-- Pairing loads vanish outside the actual closed test support. -/
theorem pairing_support (u : ScalarH1 C ha) (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, q ∉ tsupport X.field → pairing Γ h ha C u X q = 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  filter_upwards [pairing_ae Γ h ha C u X] with q hq hn
  rw [hq,image_eq_zero_of_notMem_tsupport hn,inner_zero_right]

/-- Compactly truncated positive Gram density is a bounded Euclidean multiplier. -/
theorem density_top (K : Set Plane) (hK : IsCompact K) :
    MemLp (K.indicator (fun p => Real.cosh p.1)) ∞ volume := by
  have hm : Measurable (K.indicator (fun p : Plane => Real.cosh p.1)) :=
    (Real.continuous_cosh.comp continuous_fst).measurable.indicator hK.isClosed.measurableSet
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (Real.continuous_cosh.comp continuous_fst).continuousOn
  apply memLp_top_of_bound hm.aestronglyMeasurable |B|
  filter_upwards with p
  by_cases hp : p ∈ K
  · rw [indicator_of_mem hp]
    exact (hB p hp).trans (le_abs_self B)
  · rw [indicator_of_notMem hp,norm_zero]
    exact abs_nonneg B

/-- A fixed compact test inside one native chart gives an actual density-corrected Euclidean L2 load. -/
def fluxLoad (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) (u : ScalarH1 C ha) :
    Lp ℝ 2 (volume : Measure Plane) :=
  let K := (localChart Γ h z) '' tsupport X.field
  let b := density_top K (ThinPartAmbientStokes.chart_support_compact Γ h ha z X hs)
  (b.fun_mul (scalarFunction_memLp Γ h ha z (pairing Γ h ha C u X))).toLp _

/-- This load is literally cosh times the zero-extended actual geometric pairing. -/
theorem fluxLoad_ae (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) (u : ScalarH1 C ha) :
    ∀ᵐ p, fluxLoad Γ h ha C z X hs u p =
      Real.cosh p.1*scalarFunction Γ h z (pairing Γ h ha C u X) p := by
  let K := (localChart Γ h z) '' tsupport X.field
  let b := density_top K (ThinPartAmbientStokes.chart_support_compact Γ h ha z X hs)
  have he : ∀ᵐ p, fluxLoad Γ h ha C z X hs u p =
      K.indicator (fun p => Real.cosh p.1) p*scalarFunction Γ h z (pairing Γ h ha C u X) p :=
    (show MemLp (fun p => K.indicator (fun p => Real.cosh p.1) p*scalarFunction Γ h z (pairing Γ h ha C u X) p) 2 volume from
      b.fun_mul (scalarFunction_memLp Γ h ha z (pairing Γ h ha C u X))).coeFn_toLp
  have hz := scalar_support Γ h ha z _ _ (pairing_support Γ h ha C u X)
  rw [(support_image_compact Γ h z _ X.compact hs).2] at hz
  filter_upwards [he,hz,scalar_ae Γ h ha z (pairing Γ h ha C u X)] with p hp hzero hscalar
  change fluxLoad Γ h ha C z X hs u p = _
  rw [hp]
  by_cases hk : p ∈ K
  · rw [indicator_of_mem hk]
  · have h0 : scalarFunction Γ h z (pairing Γ h ha C u X) p = 0 := hscalar.symm.trans (hzero hk)
    rw [indicator_of_notMem hk,h0,mul_zero,mul_zero]

/-- Full chart flux loads have a uniform H1-to-Euclidean-L2 bound. -/
theorem fluxLoad_bounded (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) :
    letI := scalarNormedGroup C ha
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ScalarH1 C ha, ‖fluxLoad Γ h ha C z X hs u‖ ≤ B*‖u‖ := by
  letI := scalarNormedGroup C ha
  let K := (localChart Γ h z) '' tsupport X.field
  have hK := ThinPartAmbientStokes.chart_support_compact Γ h ha z X hs
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (Real.continuous_cosh.comp continuous_fst).continuousOn
  obtain ⟨B,hB,hbound⟩ := pairing_bounded Γ h ha C X
  refine ⟨|M| *B,mul_nonneg (abs_nonneg _) hB,?_⟩
  intro u
  apply le_trans (show ‖fluxLoad Γ h ha C z X hs u‖ ≤ |M| *‖scalar Γ h ha z (pairing Γ h ha C u X)‖ from ?_) ?_
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [fluxLoad_ae Γ h ha C z X hs u,scalar_ae Γ h ha z (pairing Γ h ha C u X),
      scalar_support Γ h ha z _ _ (pairing_support Γ h ha C u X)] with p hp hscalar hzero
    rw [hp,← hscalar,norm_mul]
    by_cases hk : p ∈ K
    · exact mul_le_mul_of_nonneg_right ((hM p hk).trans (le_abs_self _)) (norm_nonneg _)
    · have he := (support_image_compact Γ h z _ X.compact hs).2
      rw [he] at hzero
      rw [hzero hk,norm_zero,mul_zero,mul_zero]
  · calc
      _ ≤ |M| *‖pairing Γ h ha C u X‖ := mul_le_mul_of_nonneg_left (scalar_norm Γ h ha z _) (abs_nonneg _)
      _ ≤ |M| *(B*‖u‖) := mul_le_mul_of_nonneg_left (hbound u) (abs_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm

/-- Compact actual gradient pairings are integrable even on infinite-volume quotients. -/
theorem pairing_integrable (u : ScalarH1 C ha) (X : ThinPartAmbientWeakTests.TestField Γ h ha) :
    Integrable (pairing Γ h ha C u X) (ThinPartAmbientVolume.metricVolume Γ h) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  exact (ThinPartAmbientWeakGraph.pairing_integrable C ha ((scalarH1Equiv C ha).symm u) X).congr
    (Filter.EventuallyEq.symm (pairing_ae Γ h ha C u X))

/-- The literal density-corrected Euclidean load is integrable, with no finite-area assumption. -/
theorem fluxLoad_integrable (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) (u : ScalarH1 C ha) :
    Integrable (fluxLoad Γ h ha C z X hs u) volume := by
  have hi := (pairing_integrable Γ h ha C u X).restrict (s := (localChart Γ h z).source)
  have hc := (ThinPartAmbientVolume.chart_integrable_iff Γ h ha z _ hi.aestronglyMeasurable).mpr hi
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
  rw [he] at hc
  have hg : Integrable (scalarFunction Γ h z (pairing Γ h ha C u X)) ThinPartAmbientVolume.coordinateVolume :=
    (integrable_indicator_iff (localChart Γ h z).open_target.measurableSet).mpr hc
  exact ((ThinPartAmbientChartTests.coordinate_integrable_iff _).mp hg).congr
    (Filter.EventuallyEq.symm (fluxLoad_ae Γ h ha C z X hs u))

/-- Exact Gram-to-Lebesgue transport of the full geometric pairing load. -/
theorem fluxLoad_integral (z : ℍ) (X : ThinPartAmbientWeakTests.TestField Γ h ha)
    (hs : tsupport X.field ⊆ (localChart Γ h z).source) (u : ScalarH1 C ha) :
    (∫ p, fluxLoad Γ h ha C z X hs u p) =
      ∫ q, pairing Γ h ha C u X q ∂ThinPartAmbientVolume.metricVolume Γ h := by
  have hi := pairing_integrable Γ h ha C u X
  have hh := ThinPartAmbientVolume.chart_integral Γ h ha z _ hi.aestronglyMeasurable.restrict
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
  rw [he] at hh
  calc
    _ = ∫ p, Real.cosh p.1*scalarFunction Γ h z (pairing Γ h ha C u X) p :=
      integral_congr_ae (fluxLoad_ae Γ h ha C z X hs u)
    _ = ∫ p, scalarFunction Γ h z (pairing Γ h ha C u X) p ∂ThinPartAmbientVolume.coordinateVolume := by
      rw [ThinPartAmbientChartTests.coordinateVolume_weighted,
        ThinPartWeightedDivergence.weighted_integral _ (by fun_prop) (fun p => (Real.cosh_pos p.1).le)]
    _ = ∫ p in (localChart Γ h z).target, pairing Γ h ha C u X (projection Γ p)
        ∂ThinPartAmbientVolume.coordinateVolume := integral_indicator (localChart Γ h z).open_target.measurableSet
    _ = ∫ q in (localChart Γ h z).source, pairing Γ h ha C u X q
        ∂ThinPartAmbientVolume.metricVolume Γ h := hh
    _ = _ := setIntegral_eq_integral_of_ae_compl_eq_zero (by
      filter_upwards [pairing_support Γ h ha C u X] with q hq hn
      exact hq (fun hx => hn (hs hx)))

/-- The complete H1 chart identity now has both sides in ordinary Euclidean coordinates. -/
theorem weak_flux_euclidean (u : ScalarH1 C ha) (z : ℍ) (V : Plane → Plane)
    (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V) (hs : tsupport V ⊆ (localChart Γ h z).target) :
    (∫ p, value C ha u (projection Γ p)*ThinPartWeightedDivergence.divergence V p) =
      -(∫ p, fluxLoad Γ h ha C z (ThinPartAmbientChartTests.fluxTest Γ h ha z V hV hc hs)
        (ThinPartAmbientChartTests.chartField_inside Γ h z _
          (ThinPartAmbientChartTests.densityFlux_compact V hc)
          ((ThinPartAmbientChartTests.densityFlux_support V).trans hs)) u p) := by
  rw [fluxLoad_integral]
  exact weak_flux_pairing Γ h ha C u z V hV hc hs

/-- Literal scalar multiplication commutes with extension of coordinate tangent fields. -/
theorem chartField_smul (z : ℍ) (f : Plane → ℝ) (V : Plane → Plane) (q : Ambient Γ) :
    letI := chartedSpace Γ h
    ThinPartAmbientChartTests.chartField Γ h z (fun p => f p • V p) q =
      f (localChart Γ h z q) • ThinPartAmbientChartTests.chartField Γ h z V q := by
  letI := chartedSpace Γ h
  by_cases hq : q ∈ (localChart Γ h z).source
  · rw [ThinPartAmbientChartTests.chartField_source Γ h z _ q hq,
      ThinPartAmbientChartTests.chartField_source Γ h z V q hq,map_smul]
  · simp only [ThinPartAmbientChartTests.chartField,indicator_of_notMem hq,smul_zero]

/-- A scalar factor in a coordinate flux becomes that same factor in its density-corrected load. -/
theorem fluxLoad_smul_ae (z : ℍ) (f : Plane → ℝ) (V : Plane → Plane)
    (hV : ContDiff ℝ 1 V) (hc : HasCompactSupport V) (hs : tsupport V ⊆ (localChart Γ h z).target)
    (hW : ContDiff ℝ 1 (fun p => f p • V p)) (hcW : HasCompactSupport (fun p => f p • V p))
    (hsW : tsupport (fun p => f p • V p) ⊆ (localChart Γ h z).target) (u : ScalarH1 C ha) :
    let X := ThinPartAmbientChartTests.fluxTest Γ h ha z V hV hc hs
    let Y := ThinPartAmbientChartTests.fluxTest Γ h ha z (fun p => f p • V p) hW hcW hsW
    let hx := ThinPartAmbientChartTests.chartField_inside Γ h z _
      (ThinPartAmbientChartTests.densityFlux_compact V hc) ((ThinPartAmbientChartTests.densityFlux_support V).trans hs)
    let hy := ThinPartAmbientChartTests.chartField_inside Γ h z _
      (ThinPartAmbientChartTests.densityFlux_compact _ hcW) ((ThinPartAmbientChartTests.densityFlux_support _).trans hsW)
    ∀ᵐ p, fluxLoad Γ h ha C z Y hy u p = f p*fluxLoad Γ h ha C z X hx u p := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  dsimp only
  let X := ThinPartAmbientChartTests.fluxTest Γ h ha z V hV hc hs
  let Y := ThinPartAmbientChartTests.fluxTest Γ h ha z (fun p => f p • V p) hW hcW hsW
  let hx := ThinPartAmbientChartTests.chartField_inside Γ h z _
    (ThinPartAmbientChartTests.densityFlux_compact V hc) ((ThinPartAmbientChartTests.densityFlux_support V).trans hs)
  let hy := ThinPartAmbientChartTests.chartField_inside Γ h z _
    (ThinPartAmbientChartTests.densityFlux_compact _ hcW) ((ThinPartAmbientChartTests.densityFlux_support _).trans hsW)
  have hfields (q : Ambient Γ) : Y.field q = f (localChart Γ h z q) • X.field q := by
    have he : ThinPartAmbientChartTests.densityFlux (fun p => f p • V p) =
        fun p => f p • ThinPartAmbientChartTests.densityFlux V p := by
      funext p
      simp only [ThinPartAmbientChartTests.densityFlux,smul_smul,mul_comm]
    change ThinPartAmbientChartTests.chartField Γ h z _ q = _
    rw [he,chartField_smul]
    rfl
  filter_upwards [fluxLoad_ae Γ h ha C z X hx u,fluxLoad_ae Γ h ha C z Y hy u,
    pull_ae Γ h ha z (pairing_ae Γ h ha C u X),pull_ae Γ h ha z (pairing_ae Γ h ha C u Y)] with p hpX hpY hX hY
  rw [hpX,hpY]
  by_cases hp : p ∈ (localChart Γ h z).target
  · have he : localChart Γ h z (projection Γ p) = p := by
      have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
      rw [← he]
      exact (localChart Γ h z).right_inv hp
    simp only [scalarFunction,indicator_of_mem hp,hX hp,hY hp,hfields,he,inner_smul_right,smul_eq_mul]
    ring
  · simp only [scalarFunction,indicator_of_notMem hp,mul_zero]

/-- Compact continuous Euclidean scalars give both L2 tests and bounded multipliers. -/
theorem compact_euclidean (f : Plane → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) :
    MemLp f 2 volume ∧ MemLp f ∞ volume := by
  constructor
  · apply (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr
    have hf2 : Continuous (fun p => f p^2) := by fun_prop
    have hc2 : HasCompactSupport (fun p => f p^2) := by
      simpa only [Function.comp_def] using hc.comp_left (g := fun r : ℝ => r^2) (by norm_num)
    exact hf2.integrable_of_hasCompactSupport hc2
  · obtain ⟨B,hB⟩ := hc.exists_bound_of_continuous hf
    exact memLp_top_of_bound hf.aestronglyMeasurable B (Eventually.of_forall hB)

/-- Actual multiplication on ordinary Euclidean L2. -/
def euclideanMultiply (a : Plane → ℝ) (ha' : MemLp a ∞ volume) (f : Lp ℝ 2 (volume : Measure Plane)) :
    Lp ℝ 2 (volume : Measure Plane) := (ha'.fun_mul (Lp.memLp f)).toLp _

theorem euclideanMultiply_ae (a : Plane → ℝ) (ha' : MemLp a ∞ volume)
    (f : Lp ℝ 2 (volume : Measure Plane)) :
    ∀ᵐ p, euclideanMultiply a ha' f p = a p*f p :=
  (show MemLp (fun p => a p*f p) 2 volume from ha'.fun_mul (Lp.memLp f)).coeFn_toLp

/-- The directional derivative of an actual compact C1 cutoff is again a compact continuous multiplier. -/
theorem cutoff_derivative_memLp (a : Plane → ℝ) (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a) (v : Plane) :
    MemLp (fun p => fderiv ℝ a p v) 2 volume ∧ MemLp (fun p => fderiv ℝ a p v) ∞ volume := by
  apply compact_euclidean
  · exact (ha'.continuous_fderiv (by norm_num)).clm_apply continuous_const
  · exact hc.fderiv_apply ℝ v

/-- A constant-direction field inherits its scalar cutoff's strict interior support. -/
theorem direction_support (a : Plane → ℝ) (v : Plane) :
    tsupport (fun p => a p • v) ⊆ tsupport a := by
  apply closure_mono
  intro p hp hn
  exact hp (by simp only [hn,zero_smul])

variable (z : ℍ) (a : Plane → ℝ) (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
variable (hs : tsupport a ⊆ (localChart Γ h z).target)

/-- The fixed compact tangent field used to represent one localized Euclidean weak derivative. -/
def directionTest (v : Plane) : ThinPartAmbientWeakTests.TestField Γ h ha :=
  ThinPartAmbientChartTests.fluxTest Γ h ha z (fun p => a p • v) (ha'.smul contDiff_const)
    hc.smul_right ((direction_support a v).trans hs)

theorem directionTest_inside (v : Plane) :
    tsupport (directionTest Γ h ha z a ha' hc hs v).field ⊆ (localChart Γ h z).source :=
  ThinPartAmbientChartTests.chartField_inside Γ h z _
    (ThinPartAmbientChartTests.densityFlux_compact _ hc.smul_right)
    ((ThinPartAmbientChartTests.densityFlux_support _).trans ((direction_support a v).trans hs))

/-- Literal localized chart value, extended by zero in the whole Euclidean plane. -/
def localizedValue (u : ScalarH1 C ha) : Lp ℝ 2 (volume : Measure Plane) :=
  euclideanMultiply a (compact_euclidean a ha'.continuous hc).2 (scalar Γ h ha z (value C ha u))

/-- The full weak directional derivative has a geometric gradient term and the actual cutoff derivative term. -/
def localizedDerivative (v : Plane) (u : ScalarH1 C ha) : Lp ℝ 2 (volume : Measure Plane) :=
  fluxLoad Γ h ha C z (directionTest Γ h ha z a ha' hc hs v)
    (directionTest_inside Γ h ha z a ha' hc hs v) u +
    euclideanMultiply (fun p => fderiv ℝ a p v) (cutoff_derivative_memLp a ha' hc v).2
      (scalar Γ h ha z (value C ha u))

/-- Exact localized scalar representative; the zero extension remains explicit. -/
theorem localizedValue_ae (u : ScalarH1 C ha) :
    ∀ᵐ p, localizedValue Γ h ha C z a ha' hc u p = a p*scalarFunction Γ h z (value C ha u) p := by
  filter_upwards [euclideanMultiply_ae a (compact_euclidean a ha'.continuous hc).2
    (scalar Γ h ha z (value C ha u)),scalar_ae Γ h ha z (value C ha u)] with p hp hq
  exact hp.trans (congrArg (a p*·) hq)

/-- Full Euclidean weak derivative identity against every genuine compact C1 scalar test. -/
theorem localized_weak (v : Plane) (u : ScalarH1 C ha)
    (f : Plane → ℝ) (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) :
    Integrable (fun p => localizedValue Γ h ha C z a ha' hc u p*fderiv ℝ f p v) volume ∧
    Integrable (fun p => localizedDerivative Γ h ha C z a ha' hc hs v u p*f p) volume ∧
    (∫ p, localizedValue Γ h ha C z a ha' hc u p*fderiv ℝ f p v) =
      -(∫ p, localizedDerivative Γ h ha C z a ha' hc hs v u p*f p) := by
  let V : Plane → Plane := fun p => a p • v
  have hV : ContDiff ℝ 1 V := ha'.smul contDiff_const
  have hcV : HasCompactSupport V := hc.smul_right
  have hsV : tsupport V ⊆ (localChart Γ h z).target := (direction_support a v).trans hs
  let W : Plane → Plane := fun p => f p • V p
  have hW : ContDiff ℝ 1 W := hf.smul hV
  have hcW : HasCompactSupport W := by
    change HasCompactSupport (f • V)
    exact hcV.smul_left
  have hsW : tsupport W ⊆ (localChart Γ h z).target := by
    apply (closure_mono (show Function.support W ⊆ Function.support V from ?_)).trans hsV
    intro p hp hn
    exact hp (by simp only [W,hn,smul_zero])
  let X := directionTest Γ h ha z a ha' hc hs v
  let hx := directionTest_inside Γ h ha z a ha' hc hs v
  let Y := ThinPartAmbientChartTests.fluxTest Γ h ha z W hW hcW hsW
  let hy := ThinPartAmbientChartTests.chartField_inside Γ h z _
    (ThinPartAmbientChartTests.densityFlux_compact W hcW) ((ThinPartAmbientChartTests.densityFlux_support W).trans hsW)
  let d := euclideanMultiply (fun p => fderiv ℝ a p v) (cutoff_derivative_memLp a ha' hc v).2
    (scalar Γ h ha z (value C ha u))
  have iA : Integrable (fun p => localizedValue Γ h ha C z a ha' hc u p*fderiv ℝ f p v) volume :=
    (Lp.memLp (localizedValue Γ h ha C z a ha' hc u)).integrable_mul
    (cutoff_derivative_memLp f hf hfc v).1
  have iB : Integrable (fun p => d p*f p) volume := (Lp.memLp d).integrable_mul (compact_euclidean f hf.continuous hfc).1
  have iC : Integrable (fun p => fluxLoad Γ h ha C z X hx u p*f p) volume :=
    (Lp.memLp (fluxLoad Γ h ha C z X hx u)).integrable_mul
    (compact_euclidean f hf.continuous hfc).1
  have iD : Integrable (fun p => localizedDerivative Γ h ha C z a ha' hc hs v u p*f p) volume :=
    (Lp.memLp (localizedDerivative Γ h ha C z a ha' hc hs v u)).integrable_mul
    (compact_euclidean f hf.continuous hfc).1
  refine ⟨iA,iD,?_⟩
  have hw := weak_flux_euclidean Γ h ha C u z W hW hcW hsW
  have hleft : (∫ p, value C ha u (projection Γ p)*ThinPartWeightedDivergence.divergence W p) =
      (∫ p, localizedValue Γ h ha C z a ha' hc u p*fderiv ℝ f p v)+(∫ p, d p*f p) := by
    rw [← integral_add iA iB]
    apply integral_congr_ae
    filter_upwards [localizedValue_ae Γ h ha C z a ha' hc u,
      euclideanMultiply_ae (fun p => fderiv ℝ a p v) (cutoff_derivative_memLp a ha' hc v).2
        (scalar Γ h ha z (value C ha u)),scalar_ae Γ h ha z (value C ha u)] with p hp hd hscalar
    change _ = localizedValue Γ h ha C z a ha' hc u p*fderiv ℝ f p v+d p*f p
    rw [hp,show d p = _ from hd,hscalar]
    by_cases ht : p ∈ (localChart Γ h z).target
    · have hdiv : ThinPartWeightedDivergence.divergence W p =
          a p*fderiv ℝ f p v+f p*fderiv ℝ a p v := by
        rw [ThinPartWeightedDivergence.divergence_smul f hf V hV,
          ThinPartAmbientChartTests.directional_divergence a ha' v p]
        change f p*fderiv ℝ a p v+fderiv ℝ f p (a p • v) = _
        rw [map_smul,smul_eq_mul]
        ring
      rw [hdiv,scalarFunction,indicator_of_mem ht]
      ring
    · have hz : ThinPartWeightedDivergence.divergence W p = 0 := by
        by_contra hn
        exact ht (hsW (ThinPartAmbientChartTests.planar_divergence_support W hn))
      simp only [hz,scalarFunction,indicator_of_notMem ht,mul_zero,zero_mul,zero_add]
  have hright : (∫ p, fluxLoad Γ h ha C z Y hy u p) =
      ∫ p, fluxLoad Γ h ha C z X hx u p*f p := by
    apply integral_congr_ae
    filter_upwards [fluxLoad_smul_ae Γ h ha C z f V hV hcV hsV hW hcW hsW u] with p hp
    exact hp.trans (mul_comm _ _)
  have hsum : (∫ p, localizedDerivative Γ h ha C z a ha' hc hs v u p*f p) =
      (∫ p, fluxLoad Γ h ha C z X hx u p*f p)+(∫ p, d p*f p) := by
    rw [← integral_add iC iB]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add (fluxLoad Γ h ha C z X hx u) d] with p hp
    change (fluxLoad Γ h ha C z X hx u+d) p*f p = _
    rw [hp,Pi.add_apply,add_mul]
  change _ = -(∫ p, fluxLoad Γ h ha C z Y hy u p) at hw
  rw [hleft,hright] at hw
  rw [hsum]
  linarith

/-- A literal bounded multiplier has its stated Euclidean L2 operator bound. -/
theorem euclideanMultiply_norm (b : Plane → ℝ) (hb : MemLp b ∞ volume)
    (f : Lp ℝ 2 (volume : Measure Plane)) (M : ℝ) (hM : ∀ p, ‖b p‖ ≤ M) :
    ‖euclideanMultiply b hb f‖ ≤ M*‖f‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [euclideanMultiply_ae b hb f] with p hp
  rw [hp,norm_mul]
  exact mul_le_mul_of_nonneg_right (hM p) (norm_nonneg _)

/-- Actual localized scalar values and weak directional derivatives have a common uniform H1 bound. -/
theorem localized_bounded (v : Plane) :
    letI := scalarNormedGroup C ha
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u : ScalarH1 C ha,
      ‖localizedValue Γ h ha C z a ha' hc u‖+
        ‖localizedDerivative Γ h ha C z a ha' hc hs v u‖ ≤ B*‖u‖ := by
  letI := scalarNormedGroup C ha
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuous ha'.continuous
  obtain ⟨N,hN⟩ := (hc.fderiv_apply ℝ v).exists_bound_of_continuous
    ((ha'.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  obtain ⟨B,hB,hbound⟩ := fluxLoad_bounded Γ h ha C z (directionTest Γ h ha z a ha' hc hs v)
    (directionTest_inside Γ h ha z a ha' hc hs v)
  refine ⟨|M|+B+|N|,by positivity,?_⟩
  intro u
  have hu := h1_scalar_norm Γ h ha C z u
  have hval : ‖localizedValue Γ h ha C z a ha' hc u‖ ≤ |M| *‖u‖ := by
    apply (euclideanMultiply_norm a (compact_euclidean a ha'.continuous hc).2 _ |M|
      (fun p => (hM p).trans (le_abs_self M))).trans
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have hder : ‖euclideanMultiply (fun p => fderiv ℝ a p v) (cutoff_derivative_memLp a ha' hc v).2
      (scalar Γ h ha z (value C ha u))‖ ≤ |N| *‖u‖ := by
    apply (euclideanMultiply_norm _ (cutoff_derivative_memLp a ha' hc v).2 _ |N|
      (fun p => (hN p).trans (le_abs_self N))).trans
    exact mul_le_mul_of_nonneg_left hu (abs_nonneg _)
  have hd := norm_add_le (fluxLoad Γ h ha C z (directionTest Γ h ha z a ha' hc hs v)
    (directionTest_inside Γ h ha z a ha' hc hs v) u)
    (euclideanMultiply (fun p => fderiv ℝ a p v) (cutoff_derivative_memLp a ha' hc v).2
      (scalar Γ h ha z (value C ha u)))
  change ‖localizedValue Γ h ha C z a ha' hc u‖+‖_+_‖ ≤ _
  nlinarith [hbound u]

/-- A genuine compact Euclidean cutoff can be chosen identically one on any compact interior set. -/
theorem compact_cutoff (K U : Set Plane) (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (b : Plane → ℝ) (hb : ContDiff ℝ 1 b) (hc : HasCompactSupport b),
      tsupport b ⊆ U ∧ ∀ p ∈ K, b p = 1 := by
  obtain ⟨O,hO,hKO,hOc⟩ := exists_isOpen_superset_and_isCompact_closure hK
  obtain ⟨V,hV,hKV,hVU⟩ := hK.exists_isOpen_closure_subset
    ((hU.inter hO).mem_nhdsSet.mpr (subset_inter hKU hKO))
  obtain ⟨b,hb,_,hs,hb1⟩ := exists_contDiff_support_eq_eq_one_iff (n := (1 : ℕ∞)) hV hK.isClosed hKV
  have hcv : IsCompact (closure V) := hOc.of_isClosed_subset isClosed_closure
    (hVU.trans (inter_subset_right.trans subset_closure))
  have hts : tsupport b = closure V := congrArg closure hs
  refine ⟨b,hb,?_,?_,fun p hp => (hb1 p).mp hp⟩
  · rw [HasCompactSupport,hts]
    exact hcv
  · rw [hts]
    exact hVU.trans inter_subset_left

/-- A plateau cutoff exactly preserves the zero-extended chart value of a supported H1 element. -/
theorem localizedValue_recovers (K : Set (Ambient Γ))
    (hK : K ⊆ (localChart Γ h z).source) (hb : ∀ p ∈ (localChart Γ h z) '' K, a p = 1)
    (u : ScalarH1 C ha)
    (hu : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, q ∉ K → value C ha u q = 0) :
    localizedValue Γ h ha C z a ha' hc u = scalar Γ h ha z (value C ha u) := by
  apply Lp.ext
  filter_upwards [localizedValue_ae Γ h ha C z a ha' hc u,scalar_ae Γ h ha z (value C ha u),
    pull_ae Γ h ha z hu] with p hp hscalar hzero
  rw [hp,hscalar]
  by_cases ht : p ∈ (localChart Γ h z).target
  · rw [scalarFunction,indicator_of_mem ht]
    by_cases hk : projection Γ p ∈ K
    · have he : localChart Γ h z (projection Γ p) = p := by
        have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h z)
        rw [← he]
        exact (localChart Γ h z).right_inv ht
      rw [hb p ⟨projection Γ p,hk,he⟩,one_mul]
    · rw [hzero ht hk,mul_zero]
  · simp only [scalarFunction,indicator_of_notMem ht,mul_zero]

/-- The existing actual compact H1 multipliers admit exact full-plane weak-L2 chart localization. -/
theorem cutoff_localization (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P 𝓘(ℝ,ℝ) ∞ g)
    (hgc : HasCompactSupport g) (hgs : tsupport g ⊆ (localChart Γ h z).source) :
    ∃ (b : Plane → ℝ) (hb : ContDiff ℝ 1 b) (hbc : HasCompactSupport b)
      (hbs : tsupport b ⊆ (localChart Γ h z).target),
      ∀ u : ScalarH1 C ha,
        localizedValue Γ h ha C z b hb hbc (ThinPartH1Cutoff.cutoff Γ h ha C g hg hgc u) =
          scalar Γ h ha z (value C ha (ThinPartH1Cutoff.cutoff Γ h ha C g hg hgc u)) := by
  have hK := support_image_compact Γ h z (tsupport g) hgc hgs
  obtain ⟨b,hb,hbc,hbs,hb1⟩ := compact_cutoff ((localChart Γ h z) '' tsupport g)
    (localChart Γ h z).target hK.1 (localChart Γ h z).open_target
    (by rintro p ⟨q,hq,rfl⟩; exact (localChart Γ h z).map_source (hgs hq))
  refine ⟨b,hb,hbc,hbs,?_⟩
  intro u
  exact localizedValue_recovers Γ h ha C z b hb hbc (tsupport g) hgs hb1 _
    (ThinPartH1Cutoff.cutoff_zero_off_support Γ h ha C g hg hgc u)

include hs in
/-- A nonzero continuous scalar at an actual chart point gives a nonzero localized H1 value. -/
theorem localized_smooth_nonzero (g : Ambient Γ → ℝ)
    (hg : letI := chartedSpace Γ h; letI := analytic_manifold Γ h ha; ContMDiff P 𝓘(ℝ,ℝ) ∞ g)
    (hgc : HasCompactSupport g) (p : Plane) (hp : p ∈ (localChart Γ h z).target)
    (hap : a p ≠ 0) (hgp : g (projection Γ p) ≠ 0) :
    localizedValue Γ h ha C z a ha' hc (ThinPartAmbientSmoothScalar.smoothH1 Γ h ha C g hg hgc) ≠ 0 := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let u := ThinPartAmbientSmoothScalar.smoothH1 Γ h ha C g hg hgc
  have hval : ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, value C ha u q = g q :=
    (ThinPartAmbientWeakTests.compact_memLp Γ h ha g hg.continuous hgc).coeFn_toLp
  have he : ∀ᵐ x, localizedValue Γ h ha C z a ha' hc u x = a x*g (projection Γ x) := by
    filter_upwards [localizedValue_ae Γ h ha C z a ha' hc u,pull_ae Γ h ha z hval] with x hx hq
    rw [hx]
    by_cases ht : x ∈ (localChart Γ h z).target
    · rw [scalarFunction,indicator_of_mem ht,hq ht]
    · have ha0 : a x = 0 := image_eq_zero_of_notMem_tsupport (fun hsx => ht (hs hsx))
      simp only [ha0,zero_mul]
  intro hz
  have hzero : ∀ᵐ x, a x*g (projection Γ x) = 0 := by
    filter_upwards [he,Lp.coeFn_zero ℝ 2 (volume : Measure Plane)] with x hx h0
    rw [hz] at hx
    exact hx.symm.trans h0
  have hf : Continuous (fun x : Plane => a x*g (projection Γ x)) :=
    ha'.continuous.mul (hg.continuous.comp ((ambientProjection_continuous Γ).comp (lift_continuous 1)))
  have heq := (Continuous.ae_eq_iff_eq volume hf continuous_const).mp hzero
  exact (mul_ne_zero hap hgp) (congrFun heq p)

/-- Genuine cyclic geometry realizes a nonzero zero-extended Euclidean weak-H1 localization. -/
theorem genuine_cyclic_localization :
    let Γ := periodGroup 1
    let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
    let ha := ThinPartAmbientCharts.cyclic_analytic 1
    let C := ThinPartAmbientL2.canonicalCover Γ h
    ∃ (z : ℍ) (a : Plane → ℝ) (ha' : ContDiff ℝ 1 a) (hc : HasCompactSupport a)
      (hs : tsupport a ⊆ (localChart Γ h z).target) (u : ScalarH1 C ha),
      localizedValue Γ h ha C z a ha' hc u ≠ 0 := by
  let Γ := periodGroup 1
  let h := ThinPartAmbientCharts.cyclic_localDisjoint 1
  let ha := ThinPartAmbientCharts.cyclic_analytic 1
  let C := ThinPartAmbientL2.canonicalCover Γ h
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let q : Ambient Γ := ambientProjection Γ (lift 1 (0,0))
  have hq : q ∈ (localChart Γ h q.out).source := by
    have hh := localChart_cover Γ h q.out
    change Quotient.mk'' q.out ∈ (localChart Γ h q.out).source at hh
    simpa only [Quotient.out_eq] using hh
  let p := localChart Γ h q.out q
  have hp : p ∈ (localChart Γ h q.out).target := (localChart Γ h q.out).map_source hq
  obtain ⟨b,_,hb⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := P) p).mem_iff.mp
    ((localChart Γ h q.out).open_target.mem_nhds hp)
  have hbc : ContDiff ℝ 1 (b : Plane → ℝ) := (contMDiff_iff_contDiff.mp b.contMDiff).of_le (by simp)
  obtain ⟨g,hg,hgc,hgq,_⟩ := ThinPartH1Cutoff.exists_nonzero_cutoff Γ h ha C q
  refine ⟨q.out,b,hbc,b.hasCompactSupport,hb,ThinPartAmbientSmoothScalar.smoothH1 Γ h ha C g hg hgc,?_⟩
  apply localized_smooth_nonzero Γ h ha C q.out b hbc b.hasCompactSupport hb g hg hgc p hp
  · rw [b.eq_one]
    norm_num
  · have he : projection Γ p = q := by
      change projection Γ (localChart Γ h q.out q) = q
      have he : ((localChart Γ h q.out).symm : Plane → Ambient Γ) = projection Γ := funext (localChart_symm Γ h q.out)
      rw [← he]
      exact (localChart Γ h q.out).left_inv hq
    rw [he,hgq]
    norm_num

end Bolza.ThinPartEuclideanH1
