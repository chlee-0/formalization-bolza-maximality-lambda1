/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAmbientMetric

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartAmbientVolume
open Topology MeasureTheory Filter Set Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal
open ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ, Plane)
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ))

/-- The ambient volume uses the original quotient topology's Borel sets. -/
def measurableSpace : MeasurableSpace (Ambient Γ) := borel _
attribute [instance] measurableSpace

theorem borelSpace : BorelSpace (Ambient Γ) := ⟨rfl⟩
attribute [instance] borelSpace

/-- Actual Gram matrix of each inverse chart in the constructed ambient metric. -/
def chartGram (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) (p : Plane) :
    Matrix (Fin 2) (Fin 2) ℝ := by
  letI := chartedSpace Γ h
  exact fun i j =>
  ThinPartAmbientMetric.metricMap Γ h ha ((localChart Γ h z).symm p)
    (mfderiv P P (localChart Γ h z).symm p (ThinPartFermiMetricVolume.coordinateVector i))
    (mfderiv P P (localChart Γ h z).symm p (ThinPartFermiMetricVolume.coordinateVector j))

/-- Actual chart tangent pullback identifies the matrix, including its normalization. -/
theorem chartGram_eq (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) (p : Plane) :
    chartGram Γ h ha z p = ThinPartFermiMetricVolume.gram 1 p.1 := by
  letI := chartedSpace Γ h
  ext i j
  change ThinPartAmbientMetric.metricMap Γ h ha ((localChart Γ h z).symm p)
    (mfderiv P P (localChart Γ h z).symm p (ThinPartFermiMetricVolume.coordinateVector i))
    (mfderiv P P (localChart Γ h z).symm p (ThinPartFermiMetricVolume.coordinateVector j)) =
    ThinPartFermiRiemannian.modelForm 1 p.1
      (ThinPartFermiMetricVolume.coordinateVector i) (ThinPartFermiMetricVolume.coordinateVector j)
  exact (ThinPartAmbientMetric.metric_chart Γ h ha z p
    (ThinPartFermiMetricVolume.coordinateVector i) (ThinPartFermiMetricVolume.coordinateVector j)).trans
      (ThinPartFermiRiemannian.modelForm_apply 1 p.1 _ _).symm

theorem chart_density (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) (p : Plane) :
    Real.sqrt (chartGram Γ h ha z p).det = Real.cosh p.1 := by
  rw [chartGram_eq,ThinPartFermiMetricVolume.gram_det]
  simp [Real.sqrt_sq (Real.cosh_pos p.1).le]

/-- Actual Gram-density coordinate measure, not a free ambient-volume parameter. -/
def coordinateVolume : Measure Plane := ThinPartFermiMetricVolume.coordinateVolume 1

theorem coordinateVolume_eq : coordinateVolume = ThinPartFermiVolume.area 1 :=
  ThinPartFermiMetricVolume.coordinateVolume_eq 1 zero_lt_one

theorem coordinate_setLIntegral (s : Set Plane) (hs : MeasurableSet s) (f : Plane → ℝ≥0∞) :
    (∫⁻ p in s, f p ∂coordinateVolume) =
      ∫⁻ p in s, ENNReal.ofReal (Real.cosh p.1)*f p := by
  rw [coordinateVolume_eq,ThinPartFermiVolume.area,restrict_withDensity hs]
  simpa only [one_mul,Pi.mul_apply] using lintegral_withDensity_eq_lintegral_mul_non_measurable _
    (by fun_prop : Measurable (fun p : Plane => ENNReal.ofReal (1*Real.cosh p.1)))
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) f

/-- Exact determinant in the literal ordered real product basis. -/
theorem determinant_columns (L : Plane →L[ℝ] Plane) :
    LinearMap.det L.toLinearMap =
      (L (1,0)).1*(L (0,1)).2-(L (0,1)).1*(L (1,0)).2 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![(L (1,0)).1,(L (0,1)).1;(L (1,0)).2,(L (0,1)).2]
  have he : L.toLinearMap = Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) M := by
    apply LinearMap.ext
    intro v
    have hv : v = v.1 • (1,0)+v.2 • (0,1) := by ext <;> simp
    rw [Matrix.toLin_finTwoProd_apply]
    conv_lhs => rw [hv,map_add,map_smul,map_smul]
    ext <;> simp [Prod.fst_add,Prod.snd_add] <;> ring
  rw [he,LinearMap.det_toLin,Matrix.det_fin_two]
  rfl

/-- Full bilinear metric preservation derives the actual absolute-Jacobian density law. -/
theorem metric_density_change (r s : ℝ) (L : Plane →L[ℝ] Plane)
    (hL : ∀ v u, ThinPartCollarCylinder.metric 1 s (L v) (L u) =
      ThinPartCollarCylinder.metric 1 r v u) :
    Real.cosh s*|LinearMap.det L.toLinearMap| = Real.cosh r := by
  have h0 := hL (1,0) (1,0)
  have h1 := hL (0,1) (0,1)
  have hc := hL (1,0) (0,1)
  simp only [ThinPartCollarCylinder.metric,one_mul,mul_one,zero_mul,mul_zero,add_zero,zero_add] at h0 h1 hc
  rw [determinant_columns]
  apply (sq_eq_sq₀ (mul_nonneg (Real.cosh_pos s).le (abs_nonneg _)) (Real.cosh_pos r).le).mp
  rw [mul_pow,sq_abs]
  calc
    _ = ((L (1,0)).1*(L (1,0)).1+Real.cosh s^2*(L (1,0)).2*(L (1,0)).2)*
        ((L (0,1)).1*(L (0,1)).1+Real.cosh s^2*(L (0,1)).2*(L (0,1)).2)-
        ((L (1,0)).1*(L (0,1)).1+Real.cosh s^2*(L (1,0)).2*(L (0,1)).2)^2 := by ring
    _ = Real.cosh r^2 := by rw [h0,h1,hc]; ring

/-- Actual coordinate change between two actual ambient quotient charts. -/
def transition (h : LocalDisjoint Γ) (z u : ℍ) : OpenPartialHomeomorph Plane Plane :=
  (localChart Γ h z).symm.trans (localChart Γ h u)

/-- The actual transition derivative preserves the actual two Fermi coefficient forms. -/
theorem transition_metric (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z u : ℍ) (p v w : Plane)
    (hp : p ∈ (transition Γ h z u).source) :
    ThinPartCollarCylinder.metric 1 (transition Γ h z u p).1
      (fderiv ℝ (transition Γ h z u) p v) (fderiv ℝ (transition Γ h z u) p w) =
      ThinPartCollarCylinder.metric 1 p.1 v w := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  let e := localChart Γ h z
  let f := localChart Γ h u
  have hp0 : p ∈ e.target := hp.1
  have hq : e.symm p ∈ f.source := hp.2
  have he := mdifferentiable_of_mem_atlas (I := P) (chart_mem Γ h z)
  have hf := mdifferentiable_of_mem_atlas (I := P) (chart_mem Γ h u)
  have hd (v : Plane) : fderiv ℝ (transition Γ h z u) p v =
      (hf.mfderiv hq) (mfderiv P P e.symm p v) := by
    have hh := mfderiv_comp_apply_of_eq p (hf.mdifferentiableAt hq)
      (he.mdifferentiableAt_symm hp0) rfl v
    rw [mfderiv_eq_fderiv] at hh
    exact hh
  have hv (v : Plane) : mfderiv P P f.symm (transition Γ h z u p)
      (fderiv ℝ (transition Γ h z u) p v) = mfderiv P P e.symm p v := by
    change (hf.mfderiv hq).symm (fderiv ℝ (transition Γ h z u) p v) = _
    rw [hd]
    exact (hf.mfderiv hq).symm_apply_apply _
  have hm := ThinPartAmbientMetric.metric_chart Γ h ha u (transition Γ h z u p)
    (fderiv ℝ (transition Γ h z u) p v) (fderiv ℝ (transition Γ h z u) p w)
  have hz := ThinPartAmbientMetric.metric_chart Γ h ha z p v w
  have hvw := congrArg₂ (fun a b : Plane => ThinPartAmbientMetric.metricMap Γ h ha
    (f.symm (transition Γ h z u p)) a b) (hv v) (hv w)
  have hpoint := congrArg (fun q : Ambient Γ => ThinPartAmbientMetric.metricMap Γ h ha q
    (mfderiv P P e.symm p v) (mfderiv P P e.symm p w)) (f.left_inv hq)
  exact hm.symm.trans (hvw.trans (hpoint.trans hz))

theorem transition_density (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z u : ℍ) (p : Plane)
    (hp : p ∈ (transition Γ h z u).source) :
    Real.cosh (transition Γ h z u p).1*
      |LinearMap.det (fderiv ℝ (transition Γ h z u) p).toLinearMap| = Real.cosh p.1 :=
  metric_density_change p.1 _ _ (fun v w => transition_metric Γ h ha z u p v w hp)

/-- Genuine local change of variables for actual chart overlaps and their Gram densities. -/
theorem transition_lintegral (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z u : ℍ)
    (f : Plane → ℝ≥0∞) :
    (∫⁻ p in (transition Γ h z u).target, f p ∂coordinateVolume) =
      ∫⁻ p in (transition Γ h z u).source, f (transition Γ h z u p) ∂coordinateVolume := by
  let e := transition Γ h z u
  have hm := ThinPartAmbientCharts.transition_analytic Γ h ha z u
  have hd (p : Plane) (hp : p ∈ e.source) : HasFDerivWithinAt e (fderiv ℝ e p) e.source p :=
    (((hm p hp).contDiffAt (e.open_source.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hc := lintegral_image_eq_lintegral_abs_det_fderiv_mul ((volume : Measure ℝ).prod volume)
    e.open_source.measurableSet hd e.injOn
    (fun p => ENNReal.ofReal (Real.cosh p.1)*f p)
  rw [coordinate_setLIntegral e.target e.open_target.measurableSet,
    coordinate_setLIntegral e.source e.open_source.measurableSet]
  change (∫⁻ p in e.target, ENNReal.ofReal (Real.cosh p.1)*f p ∂((volume : Measure ℝ).prod volume)) =
    ∫⁻ p in e.source, ENNReal.ofReal (Real.cosh p.1)*f (e p) ∂((volume : Measure ℝ).prod volume)
  rw [e.image_source_eq_target] at hc
  rw [hc]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem e.open_source.measurableSet] with p hp
  have hd := transition_density Γ h ha z u p hp
  rw [← mul_assoc,← ENNReal.ofReal_mul (abs_nonneg _)]
  rw [mul_comm _ (Real.cosh (e p).1),hd]

/-- Actual inverse chart functions are globally continuous even though forward branches are local. -/
theorem inverseChart_continuous (h : LocalDisjoint Γ) (z : ℍ) :
    Continuous ((localChart Γ h z).symm : Plane → Ambient Γ) := by
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = ambientProjection Γ ∘ lift 1 :=
    funext (localChart_symm Γ h z)
  rw [he]
  exact (ambientProjection_continuous Γ).comp (lift_continuous 1)

/-- Actual local metric volume pushed through an actual inverse chart. -/
def chartMeasure (h : LocalDisjoint Γ) (z : ℍ) : Measure (Ambient Γ) :=
  Measure.map (localChart Γ h z).symm (coordinateVolume.restrict (localChart Γ h z).target)

theorem chartMeasure_restrict (h : LocalDisjoint Γ) (z : ℍ) (s : Set (Ambient Γ))
    (hs : MeasurableSet s) :
    (chartMeasure Γ h z).restrict s = Measure.map (localChart Γ h z).symm
      (coordinateVolume.restrict ((localChart Γ h z).target ∩ (localChart Γ h z).symm ⁻¹' s)) := by
  rw [chartMeasure,Measure.restrict_map (inverseChart_continuous Γ h z).measurable hs,
    Measure.restrict_restrict ((inverseChart_continuous Γ h z).measurable hs),Set.inter_comm]

theorem chartMeasure_support (h : LocalDisjoint Γ) (z : ℍ) :
    (chartMeasure Γ h z).restrict (localChart Γ h z).source = chartMeasure Γ h z := by
  rw [chartMeasure_restrict Γ h z _ (localChart Γ h z).open_source.measurableSet]
  have he : (localChart Γ h z).target ∩
      (localChart Γ h z).symm ⁻¹' (localChart Γ h z).source = (localChart Γ h z).target :=
    Set.inter_eq_left.mpr (localChart Γ h z).symm.mapsTo
  rw [he]
  rfl

/-- Jacobian transport proves equality of actual chart measures on every overlap. -/
theorem chartMeasure_overlap (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z u : ℍ) :
    (chartMeasure Γ h z).restrict (localChart Γ h u).source =
      (chartMeasure Γ h u).restrict (localChart Γ h z).source := by
  rw [chartMeasure_restrict Γ h z _ (localChart Γ h u).open_source.measurableSet,
    chartMeasure_restrict Γ h u _ (localChart Γ h z).open_source.measurableSet]
  apply Measure.ext_of_lintegral
  intro f hf
  rw [lintegral_map hf (inverseChart_continuous Γ h z).measurable,
    lintegral_map hf (inverseChart_continuous Γ h u).measurable]
  have he := transition_lintegral Γ h ha z u (fun p => f ((localChart Γ h u).symm p))
  have hs : (transition Γ h z u).source =
      (localChart Γ h z).target ∩ (localChart Γ h z).symm ⁻¹' (localChart Γ h u).source := rfl
  have ht : (transition Γ h z u).target =
      (localChart Γ h u).target ∩ (localChart Γ h u).symm ⁻¹' (localChart Γ h z).source := rfl
  rw [← hs,← ht,he]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (transition Γ h z u).open_source.measurableSet] with p hp
  exact congrArg f ((localChart Γ h u).left_inv hp.2).symm

/-- Compatible supported local measures glue by their supremum; no finite-cover surrogate. -/
theorem supremum_restrict {X ι : Type*} [MeasurableSpace X]
    (U : ι → Set X) (μ : ι → Measure X) (hU : ∀ i, MeasurableSet (U i))
    (hself : ∀ i, (μ i).restrict (U i) = μ i)
    (hcompat : ∀ i j, (μ i).restrict (U j) = (μ j).restrict (U i)) (i : ι) :
    (⨆ j, μ j).restrict (U i) = μ i := by
  have hub : (⨆ j, μ j) ≤ μ i+(⊤ : Measure X).restrict (U i)ᶜ := by
    apply iSup_le
    intro j
    calc
      μ j = (μ j).restrict (U i)+(μ j).restrict (U i)ᶜ :=
        (Measure.restrict_add_restrict_compl (hU i)).symm
      _ ≤ μ i+(⊤ : Measure X).restrict (U i)ᶜ := add_le_add
        (by rw [hcompat j i]; exact Measure.restrict_le_self)
        (Measure.restrict_mono_measure le_top _)
  apply le_antisymm
  · calc
      (⨆ j, μ j).restrict (U i) ≤ (μ i+(⊤ : Measure X).restrict (U i)ᶜ).restrict (U i) :=
        Measure.restrict_mono_measure hub _
      _ = μ i := by
        rw [Measure.restrict_add,Measure.restrict_restrict (hU i)]
        simp only [Set.inter_compl_self,Measure.restrict_empty,add_zero,hself]
  · calc
      μ i = (μ i).restrict (U i) := (hself i).symm
      _ ≤ (⨆ j, μ j).restrict (U i) := Measure.restrict_mono_measure (le_iSup μ i) _

/-- Global metric volume constructed from the actual supported Gram-chart measures. -/
def metricVolume (h : LocalDisjoint Γ) : Measure (Ambient Γ) := ⨆ z : ℍ, chartMeasure Γ h z

/-- The constructed global measure has the actual Riemannian Gram-density law in every chart. -/
theorem metricVolume_chart (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) :
    (metricVolume Γ h).restrict (localChart Γ h z).source = chartMeasure Γ h z :=
  supremum_restrict (fun u => (localChart Γ h u).source) (chartMeasure Γ h)
    (fun u => (localChart Γ h u).open_source.measurableSet)
    (chartMeasure_support Γ h) (chartMeasure_overlap Γ h ha) z

/-- Actual inverse charts preserve the global constructed metric volume on their full domains. -/
theorem chart_measurePreserving (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) :
    MeasurePreserving (localChart Γ h z).symm
      (coordinateVolume.restrict (localChart Γ h z).target)
      ((metricVolume Γ h).restrict (localChart Γ h z).source) :=
  ⟨(inverseChart_continuous Γ h z).measurable,(metricVolume_chart Γ h ha z).symm⟩

theorem chart_lintegral (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ)
    (f : Ambient Γ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ q in (localChart Γ h z).source, f q ∂metricVolume Γ h) =
      ∫⁻ p in (localChart Γ h z).target, f ((localChart Γ h z).symm p) ∂coordinateVolume :=
  ((chart_measurePreserving Γ h ha z).lintegral_comp hf).symm

/-- Actual chart target is exactly the Fermi preimage of the actual inverse-branch target. -/
theorem chart_target (h : LocalDisjoint Γ) (z : ℍ) :
    (localChart Γ h z).target = lift 1 ⁻¹' (branch Γ h z).target := by
  ext p
  change (p ∈ Set.univ ∧ lift 1 p ∈ (branch Γ h z).target) ↔ _
  simp

/-- Local quotient projection preserves actual native library hyperbolic volume. -/
theorem projection_branch_measurePreserving (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) :
    MeasurePreserving (ambientProjection Γ) (volume.restrict (branch Γ h z).target)
      ((metricVolume Γ h).restrict (branch Γ h z).source) := by
  have hl := (ThinPartFermiVolume.lift_measurePreserving 1 zero_lt_one).restrict_preimage
    (branch Γ h z).open_target.measurableSet
  have hc := chart_measurePreserving Γ h ha z
  rw [coordinateVolume_eq,chart_target] at hc
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = ambientProjection Γ ∘ lift 1 :=
    funext (localChart_symm Γ h z)
  rw [he] at hc
  refine ⟨(ambientProjection_continuous Γ).measurable,?_⟩
  rw [localChart_source] at hc
  rw [← hl.map_eq,Measure.map_map (ambientProjection_continuous Γ).measurable hl.measurable]
  exact hc.map_eq

/-- The original actual quotient topology is second countable by its open projection. -/
theorem second_countable : SecondCountableTopology (Ambient Γ) :=
  (IsOpenQuotientMap.of_isOpenMap_isQuotientMap (ambientProjection_open Γ)
    (isQuotientMap_quotient_mk' (s := ambientOrbit Γ))).secondCountableTopology

theorem exists_countable_charts (h : LocalDisjoint Γ) :
    ∃ S : Set ℍ, S.Countable ∧ (⋃ z ∈ S, (localChart Γ h z).source) = Set.univ := by
  letI := second_countable Γ
  have hc : Set.univ ⊆ ⋃ z : ℍ, (localChart Γ h z).source := by
    intro q hq
    apply Set.mem_iUnion.mpr
    refine ⟨q.out,?_⟩
    have hh := localChart_cover Γ h q.out
    simpa only [ambientProjection,Quotient.out_eq] using hh
  obtain ⟨S,hS,hs⟩ := isLindelof_univ.elim_countable_subcover
    (fun z : ℍ => (localChart Γ h z).source) (fun z => (localChart Γ h z).open_source) hc
  exact ⟨S,hS,Set.eq_univ_of_forall (fun q => hs (Set.mem_univ q))⟩

/-- The actual Gram chart laws characterize the constructed global measure uniquely. -/
theorem metricVolume_unique (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (ν : Measure (Ambient Γ))
    (hν : ∀ z, ν.restrict (localChart Γ h z).source = chartMeasure Γ h z) : ν = metricVolume Γ h := by
  obtain ⟨S,hS,hcover⟩ := exists_countable_charts Γ h
  have hh : ν.restrict (⋃ z ∈ S, (localChart Γ h z).source) =
      (metricVolume Γ h).restrict (⋃ z ∈ S, (localChart Γ h z).source) :=
    (Measure.restrict_biUnion_congr hS).mpr (fun z _ => (hν z).trans (metricVolume_chart Γ h ha z).symm)
  simpa only [hcover,Measure.restrict_univ] using hh

/-- Actual chart Bochner integral transport requires target a.e. strong measurability. -/
theorem chart_integral (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ)
    (f : Ambient Γ → ℝ)
    (hf : AEStronglyMeasurable f ((metricVolume Γ h).restrict (localChart Γ h z).source)) :
    (∫ p in (localChart Γ h z).target, f ((localChart Γ h z).symm p) ∂coordinateVolume) =
      ∫ q in (localChart Γ h z).source, f q ∂metricVolume Γ h := by
  have hm := chart_measurePreserving Γ h ha z
  rw [← hm.map_eq] at hf ⊢
  exact (integral_map hm.aemeasurable hf).symm

theorem chart_integrable_iff (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ)
    (f : Ambient Γ → ℝ)
    (hf : AEStronglyMeasurable f ((metricVolume Γ h).restrict (localChart Γ h z).source)) :
    Integrable (fun p => f ((localChart Γ h z).symm p))
      (coordinateVolume.restrict (localChart Γ h z).target) ↔
    Integrable f ((metricVolume Γ h).restrict (localChart Γ h z).source) :=
  (chart_measurePreserving Γ h ha z).integrable_comp hf

theorem chart_memLp_iff (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ)
    (f : Ambient Γ → ℝ) (p : ℝ≥0∞)
    (hf : AEStronglyMeasurable f ((metricVolume Γ h).restrict (localChart Γ h z).source)) :
    MemLp (fun q => f ((localChart Γ h z).symm q)) p
      (coordinateVolume.restrict (localChart Γ h z).target) ↔
    MemLp f p ((metricVolume Γ h).restrict (localChart Γ h z).source) := by
  have hm := chart_measurePreserving Γ h ha z
  rw [← hm.map_eq] at hf ⊢
  exact (memLp_map_measure_iff hf hm.aemeasurable).symm

theorem projection_branch_lintegral (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ)
    (f : Ambient Γ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ u in (branch Γ h z).target, f (ambientProjection Γ u)) =
      ∫⁻ q in (branch Γ h z).source, f q ∂metricVolume Γ h :=
  (projection_branch_measurePreserving Γ h ha z).lintegral_comp hf

theorem projection_branch_integral (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ)
    (f : Ambient Γ → ℝ)
    (hf : AEStronglyMeasurable f ((metricVolume Γ h).restrict (branch Γ h z).source)) :
    (∫ u in (branch Γ h z).target, f (ambientProjection Γ u)) =
      ∫ q in (branch Γ h z).source, f q ∂metricVolume Γ h := by
  have hm := projection_branch_measurePreserving Γ h ha z
  rw [← hm.map_eq] at hf ⊢
  exact (integral_map hm.aemeasurable hf).symm

open scoped Bundle in
theorem chartGram_inner (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) (p : Plane)
    (i j : Fin 2) :
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    chartGram Γ h ha z p i j = @inner ℝ (TangentSpace P ((localChart Γ h z).symm p)) _
      (mfderiv P P (localChart Γ h z).symm p (ThinPartFermiMetricVolume.coordinateVector i))
      (mfderiv P P (localChart Γ h z).symm p (ThinPartFermiMetricVolume.coordinateVector j)) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rfl

theorem coordinateVolume_gram (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) :
    volume.withDensity (fun p : Plane => ENNReal.ofReal (Real.sqrt (chartGram Γ h ha z p).det)) =
      coordinateVolume := by
  rw [coordinateVolume_eq]
  unfold ThinPartFermiVolume.area
  congr 1
  funext p
  rw [chart_density]
  simp

theorem metricVolume_gram_chart (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) (z : ℍ) :
    (metricVolume Γ h).restrict (localChart Γ h z).source = Measure.map (localChart Γ h z).symm
      ((volume.withDensity (fun p : Plane => ENNReal.ofReal
        (Real.sqrt (chartGram Γ h ha z p).det))).restrict (localChart Γ h z).target) := by
  rw [coordinateVolume_gram]
  exact metricVolume_chart Γ h ha z

/-- The actual Fermi Gram density is at least one everywhere. -/
theorem coordinateVolume_ge_volume : (volume : Measure Plane) ≤ coordinateVolume := by
  rw [coordinateVolume_eq,ThinPartFermiVolume.area]
  have hh : (1 : Plane → ℝ≥0∞) ≤ᵐ[volume] (fun p => ENNReal.ofReal (1*Real.cosh p.1)) := by
    apply ae_of_all
    intro p
    change 1 ≤ ENNReal.ofReal (1*Real.cosh p.1)
    rw [one_mul,← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_cosh _)
  have hm := withDensity_mono hh
  rwa [withDensity_one] at hm

theorem coordinate_open_positive (s : Set Plane) (hs : IsOpen s) (hne : s.Nonempty) :
    0 < coordinateVolume s :=
  (hs.measure_pos (volume : Measure Plane) hne).trans_le
    (Measure.le_iff'.mp coordinateVolume_ge_volume s)

/-- The actual glued metric volume is positive on every nonempty open ambient set. -/
theorem metricVolume_open_positive (h : LocalDisjoint Γ) (ha : AnalyticAction Γ)
    (U : Set (Ambient Γ)) (hU : IsOpen U) (hne : U.Nonempty) : 0 < metricVolume Γ h U := by
  obtain ⟨q,hq⟩ := hne
  let e := localChart Γ h q.out
  have hqs : q ∈ e.source := by
    rw [localChart_source]
    exact ThinPartAmbientMetric.preferred_source Γ h q
  let S := e.target ∩ e.symm ⁻¹' U
  have hs : IsOpen S := e.open_target.inter ((inverseChart_continuous Γ h q.out).isOpen_preimage U hU)
  have hn : S.Nonempty := ⟨e q,e.map_source hqs,by change e.symm (e q) ∈ U; rwa [e.left_inv hqs]⟩
  have hm : chartMeasure Γ h q.out U = coordinateVolume S := by
    rw [chartMeasure,Measure.map_apply (inverseChart_continuous Γ h q.out).measurable hU.measurableSet,
      Measure.restrict_apply ((inverseChart_continuous Γ h q.out).measurable hU.measurableSet)]
    congr 1
    exact Set.inter_comm _ _
  have hp := coordinate_open_positive S hs hn
  rw [← hm] at hp
  exact hp.trans_le (Measure.le_iff'.mp (le_iSup (chartMeasure Γ h) q.out) U)

theorem metricVolume_fullSupport (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    (metricVolume Γ h).IsOpenPosMeasure :=
  ⟨fun U hU hne => ne_of_gt (metricVolume_open_positive Γ h ha U hU hne)⟩

/-- Native local finiteness descends through actual injective inverse-branch domains. -/
theorem metricVolume_locallyFinite (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    IsLocallyFiniteMeasure (metricVolume Γ h) := by
  constructor
  intro q
  let z := q.out
  let e := branch Γ h z
  have hz : z ∈ e.target := (projection_localHomeomorph Γ h).self_mem_localInverseAt_target
  obtain ⟨s,hzs,hs,hfinite⟩ := (volume : Measure ℍ).exists_isOpen_measure_lt_top z
  let U := ambientProjection Γ '' (s ∩ e.target)
  have hU : IsOpen U := ambientProjection_open Γ _ (hs.inter e.open_target)
  have hq : q ∈ U := by
    refine ⟨z,⟨hzs,hz⟩,?_⟩
    exact Quotient.out_eq q
  have hsub : U ⊆ e.source := by
    rintro u ⟨v,⟨hv,hvt⟩,rfl⟩
    have he := e.symm.map_source hvt
    rwa [branch_symm Γ h z] at he
  have hm := (projection_branch_measurePreserving Γ h ha z).map_eq
  have he := congrArg (fun μ : Measure (Ambient Γ) => μ U) hm
  rw [Measure.map_apply (ambientProjection_continuous Γ).measurable hU.measurableSet] at he
  rw [Measure.restrict_eq_self (metricVolume Γ h) hsub] at he
  have hb : (volume.restrict e.target) (ambientProjection Γ ⁻¹' U) ≤ (volume : Measure ℍ) s := by
    rw [Measure.restrict_apply ((ambientProjection_continuous Γ).measurable hU.measurableSet)]
    apply measure_mono
    rintro v ⟨⟨u,⟨hus,hut⟩,hu⟩,hvt⟩
    have hi := (projection_localHomeomorph Γ h).injOn_localInverseAt_target hut hvt hu
    exact hi ▸ hus
  exact ⟨U,hU.mem_nhds hq,(he ▸ hb).trans_lt hfinite⟩

theorem metricVolume_sigmaFinite (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    SigmaFinite (metricVolume Γ h) := by
  letI := second_countable Γ
  letI := metricVolume_locallyFinite Γ h ha
  infer_instance

/-- A genuine positive finite-volume neighborhood of the actual ambient image of i. -/
theorem genuine_core_patch (h : LocalDisjoint Γ) (ha : AnalyticAction Γ) :
    ∃ U : Set (Ambient Γ), IsOpen U ∧ ambientProjection Γ UpperHalfPlane.I ∈ U ∧
      0 < metricVolume Γ h U ∧ metricVolume Γ h U < ⊤ := by
  letI := metricVolume_locallyFinite Γ h ha
  obtain ⟨U,hi,hU,hf⟩ := (metricVolume Γ h).exists_isOpen_measure_lt_top (ambientProjection Γ UpperHalfPlane.I)
  exact ⟨U,hU,hi,metricVolume_open_positive Γ h ha U hU ⟨_,hi⟩,hf⟩

/-- The actual cyclic model instantiates the full derived measure construction nonvacuously. -/
theorem genuine_cyclic_volume (ell : ℝ) [NeZero ell] :
    ∃ U : Set (Ambient (periodGroup ell)), IsOpen U ∧
      ambientProjection (periodGroup ell) UpperHalfPlane.I ∈ U ∧
      0 < metricVolume (periodGroup ell) (cyclic_localDisjoint ell) U ∧
      metricVolume (periodGroup ell) (cyclic_localDisjoint ell) U < ⊤ :=
  genuine_core_patch (periodGroup ell) (cyclic_localDisjoint ell) (cyclic_analytic ell)

end Bolza.ThinPartAmbientVolume
