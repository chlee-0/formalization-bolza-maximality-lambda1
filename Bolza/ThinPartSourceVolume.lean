/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartAnalyticDeck

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace Bolza.ThinPartSourceVolume
open Topology Set Filter MeasureTheory Bundle
open scoped UpperHalfPlane ContDiff Manifold ENNReal Bundle
open ThinPartFermi ThinPartFermiCovering ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "C" => 𝓘(ℝ, ℂ)
local notation "P" => 𝓘(ℝ, Plane)

section
variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ)
variable {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M] [IsManifold P ω M]
variable (pr : ℍ → M) (e : Ambient Γ ≃ₜ M)
variable (ep : ∀ z, e (ambientProjection Γ z) = pr z) (sm : IsLocalDiffeomorph C P ω pr)

/-- Actual source charts with the supplied original source topology. -/
def chart (z : ℍ) : OpenPartialHomeomorph M Plane :=
  e.symm.toOpenPartialHomeomorph.trans (localChart Γ h z)

theorem chart_source (z : ℍ) : (chart Γ h e z).source = e.symm ⁻¹' (localChart Γ h z).source := by
  ext y
  simp [chart,OpenPartialHomeomorph.trans_source]

theorem chart_target (z : ℍ) : (chart Γ h e z).target = (localChart Γ h z).target := by
  ext p
  simp [chart,OpenPartialHomeomorph.trans_target]

theorem chart_symm (z : ℍ) : ((chart Γ h e z).symm : Plane → M) = e ∘ (localChart Γ h z).symm := rfl

theorem chart_source_preimage (z : ℍ) : e ⁻¹' (chart Γ h e z).source = (localChart Γ h z).source := by
  ext q
  simp only [chart_source,Set.mem_preimage,e.symm_apply_apply]

include ep sm

/-- Compatibility is proved in the supplied original source atlas. -/
theorem chart_analytic (z : ℍ) (y : M) (hy : y ∈ (chart Γ h e z).source) :
    ContMDiffAt P P ω (chart Γ h e z) y := by
  letI := chartedSpace Γ h
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := analytic_manifold Γ h ha
  rw [chart_source] at hy
  exact (ThinPartAmbientCharts.chart_analytic Γ h ha z (e.symm y) hy).comp y
    (ThinPartSmoothSource.inverse_analytic Γ h pr e ep sm y)

/-- Inverse native charts are globally analytic; this follows from the actual projection and Fermi lift. -/
theorem native_inverse_analytic (z : ℍ) :
    letI := chartedSpace Γ h
    ContMDiff P P ω ((localChart Γ h z).symm : Plane → Ambient Γ) := by
  letI := chartedSpace Γ h
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  have he : ((localChart Γ h z).symm : Plane → Ambient Γ) = ambientProjection Γ ∘ lift 1 :=
    funext (localChart_symm Γ h z)
  rw [he]
  exact (projection_analytic Γ h ha).comp (lift_analytic 1)

theorem inverseChart_analytic (z : ℍ) : ContMDiff P P ω ((chart Γ h e z).symm : Plane → M) := by
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
  rw [chart_symm]
  exact (ThinPartSmoothSource.forward_analytic Γ h pr e ep sm).comp
    (native_inverse_analytic Γ h pr e ep sm z)

section Metric
variable [RiemannianBundle (fun y : M => TangentSpace P y)]
variable (hm : ∀ (z : ℍ) (v u : TangentSpace C z),
  @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
    upperMetric z (realTangent z v) (realTangent z u))
include hm

/-- Literal original-source inverse-chart derivatives have the Fermi tangent pairing. -/
theorem inverseChart_inner (z : ℍ) (p v u : Plane) :
    @inner ℝ (TangentSpace P ((chart Γ h e z).symm p)) _
      (mfderiv P P (chart Γ h e z).symm p v) (mfderiv P P (chart Γ h e z).symm p u) =
      ThinPartCollarCylinder.metric 1 p.1 v u := by
  letI := chartedSpace Γ h
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  rw [chart_symm]
  have he := (ThinPartSmoothSource.forward_analytic Γ h pr e ep sm).mdifferentiable (by simp)
  have hc := (native_inverse_analytic Γ h pr e ep sm z).mdifferentiable (by simp)
  simp only [mfderiv_comp p (he _) (hc p),ContinuousLinearMap.comp_apply]
  change @inner ℝ (TangentSpace P (e ((localChart Γ h z).symm p))) _
    (mfderiv P P e ((localChart Γ h z).symm p) (mfderiv P P (localChart Γ h z).symm p v))
    (mfderiv P P e ((localChart Γ h z).symm p) (mfderiv P P (localChart Γ h z).symm p u)) = _
  rw [ThinPartSmoothSource.forward_inner Γ h pr e ep sm hm,
    ThinPartAmbientMetric.installed_inner Γ h ha]
  exact ThinPartAmbientMetric.metric_chart Γ h ha z p v u

/-- Actual Gram matrix in the original source tangent fibers, in the ordered real product basis. -/
def chartGram (z : ℍ) (p : Plane) : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
  @inner ℝ (TangentSpace P ((chart Γ h e z).symm p)) _
    (mfderiv P P (chart Γ h e z).symm p (ThinPartFermiMetricVolume.coordinateVector i))
    (mfderiv P P (chart Γ h e z).symm p (ThinPartFermiMetricVolume.coordinateVector j))

theorem chartGram_eq (z : ℍ) (p : Plane) :
    chartGram Γ h e z p = ThinPartFermiMetricVolume.gram 1 p.1 := by
  ext i j
  exact (inverseChart_inner Γ h pr e ep sm hm z p _ _).trans
    (ThinPartFermiRiemannian.modelForm_apply 1 p.1 _ _).symm

theorem chart_density (z : ℍ) (p : Plane) : Real.sqrt (chartGram Γ h e z p).det = Real.cosh p.1 := by
  rw [chartGram_eq Γ h pr e ep sm hm,ThinPartFermiMetricVolume.gram_det]
  simp [Real.sqrt_sq (Real.cosh_pos p.1).le]

/-- The coordinate measure is defined from the derived original-source Gram determinant. -/
def coordinateVolume (z : ℍ) : Measure Plane :=
  volume.withDensity (fun p => ENNReal.ofReal (Real.sqrt (chartGram Γ h e z p).det))

theorem coordinateVolume_eq (z : ℍ) : coordinateVolume Γ h e z = ThinPartAmbientVolume.coordinateVolume := by
  unfold coordinateVolume ThinPartAmbientVolume.coordinateVolume ThinPartFermiMetricVolume.coordinateVolume
  congr 1
  funext p
  rw [chart_density Γ h pr e ep sm hm,ThinPartFermiMetricVolume.density_eq 1 zero_lt_one]
  simp

section Measure
variable [MeasurableSpace M] [BorelSpace M]

/-- Actual supported original-source Gram-chart measure, before global identification. -/
def chartMeasure (z : ℍ) : Measure M :=
  Measure.map (chart Γ h e z).symm ((coordinateVolume Γ h e z).restrict (chart Γ h e z).target)

theorem chartMeasure_eq_map (z : ℍ) : chartMeasure Γ h e z =
    Measure.map e (ThinPartAmbientVolume.chartMeasure Γ h z) := by
  rw [chartMeasure,coordinateVolume_eq Γ h pr e ep sm hm,chart_target,chart_symm,
    ThinPartAmbientVolume.chartMeasure,Measure.map_map e.continuous.measurable
      (ThinPartAmbientVolume.inverseChart_continuous Γ h z).measurable]

theorem chartMeasure_support (z : ℍ) :
    (chartMeasure Γ h e z).restrict (chart Γ h e z).source = chartMeasure Γ h e z := by
  rw [chartMeasure_eq_map Γ h pr e ep sm hm,Measure.restrict_map e.continuous.measurable
    (chart Γ h e z).open_source.measurableSet,chart_source_preimage,
    ThinPartAmbientVolume.chartMeasure_support]

theorem chartMeasure_overlap (z u : ℍ) :
    (chartMeasure Γ h e z).restrict (chart Γ h e u).source =
      (chartMeasure Γ h e u).restrict (chart Γ h e z).source := by
  rw [chartMeasure_eq_map Γ h pr e ep sm hm z,chartMeasure_eq_map Γ h pr e ep sm hm u,
    Measure.restrict_map e.continuous.measurable (chart Γ h e u).open_source.measurableSet,
    Measure.restrict_map e.continuous.measurable (chart Γ h e z).open_source.measurableSet,
    chart_source_preimage,chart_source_preimage,
    ThinPartAmbientVolume.chartMeasure_overlap Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)]

/-- Construct the global original-source Gram volume by compatible supported local measures. -/
def metricVolume : Measure M := ⨆ z : ℍ, chartMeasure Γ h e z

theorem metricVolume_chart (z : ℍ) :
    (metricVolume Γ h e).restrict (chart Γ h e z).source = chartMeasure Γ h e z :=
  ThinPartAmbientVolume.supremum_restrict (fun u => (chart Γ h e u).source) (chartMeasure Γ h e)
    (fun u => (chart Γ h e u).open_source.measurableSet)
    (chartMeasure_support Γ h pr e ep sm hm) (chartMeasure_overlap Γ h pr e ep sm hm) z

theorem exists_countable_charts :
    ∃ S : Set ℍ, S.Countable ∧ (⋃ z ∈ S, (chart Γ h e z).source) = Set.univ := by
  obtain ⟨S,hS,hcov⟩ := ThinPartAmbientVolume.exists_countable_charts Γ h
  refine ⟨S,hS,Set.eq_univ_of_forall (fun y => ?_)⟩
  have hy : e.symm y ∈ ⋃ z ∈ S, (localChart Γ h z).source := by rw [hcov]; trivial
  simpa only [Set.mem_iUnion,chart_source,Set.mem_preimage] using hy

/-- Countable local Gram laws characterize the global original-source measure uniquely. -/
theorem metricVolume_unique (ν : Measure M)
    (hν : ∀ z, ν.restrict (chart Γ h e z).source = chartMeasure Γ h e z) : ν = metricVolume Γ h e := by
  obtain ⟨S,hS,hcover⟩ := exists_countable_charts Γ h pr e ep sm hm
  have hh := (Measure.restrict_biUnion_congr hS).mpr
    (fun z _ => (hν z).trans (metricVolume_chart Γ h pr e ep sm hm z).symm)
  simpa only [hcover,Measure.restrict_univ] using hh

/-- Global volume transport is derived from local original-source Gram laws and uniqueness. -/
theorem map_metricVolume : Measure.map e (ThinPartAmbientVolume.metricVolume Γ h) = metricVolume Γ h e := by
  apply metricVolume_unique Γ h pr e ep sm hm
  intro z
  rw [Measure.restrict_map e.continuous.measurable (chart Γ h e z).open_source.measurableSet,
    chart_source_preimage,ThinPartAmbientVolume.metricVolume_chart Γ h (ThinPartIsometryAnalytic.groups_analytic Γ),
    chartMeasure_eq_map Γ h pr e ep sm hm]

theorem measurePreserving : MeasurePreserving e (ThinPartAmbientVolume.metricVolume Γ h) (metricVolume Γ h e) :=
  ⟨e.continuous.measurable,map_metricVolume Γ h pr e ep sm hm⟩

theorem inverse_measurePreserving : MeasurePreserving e.symm (metricVolume Γ h e) (ThinPartAmbientVolume.metricVolume Γ h) := by
  refine ⟨e.symm.continuous.measurable,?_⟩
  rw [← map_metricVolume Γ h pr e ep sm hm,Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
  have he : e.symm ∘ e = id := funext e.symm_apply_apply
  rw [he,Measure.map_id]

theorem total_volume : metricVolume Γ h e univ = ThinPartAmbientVolume.metricVolume Γ h univ := by
  have hh := congrArg (fun μ : Measure M => μ univ) (map_metricVolume Γ h pr e ep sm hm)
  simpa only [Measure.map_apply e.continuous.measurable MeasurableSet.univ,Set.preimage_univ] using hh.symm

/-- The constructed original-source Gram volume is positive on every nonempty open set. -/
theorem metricVolume_open_positive (U : Set M) (hU : IsOpen U) (hne : U.Nonempty) :
    0 < metricVolume Γ h e U := by
  rw [← map_metricVolume Γ h pr e ep sm hm,Measure.map_apply e.continuous.measurable hU.measurableSet]
  apply ThinPartAmbientVolume.metricVolume_open_positive Γ h (ThinPartIsometryAnalytic.groups_analytic Γ)
    (e ⁻¹' U) (hU.preimage e.continuous)
  obtain ⟨y,hy⟩ := hne
  obtain ⟨q,rfl⟩ := e.surjective y
  exact ⟨q,hy⟩

theorem forward_integral (f : M → ℝ) (hf : AEStronglyMeasurable f (metricVolume Γ h e)) :
    (∫ q, f (e q) ∂ThinPartAmbientVolume.metricVolume Γ h) = ∫ y, f y ∂metricVolume Γ h e := by
  have hd := measurePreserving Γ h pr e ep sm hm
  rw [← hd.map_eq] at hf ⊢
  exact (integral_map hd.aemeasurable hf).symm

theorem forward_memLp_iff (f : M → ℝ) (r : ℝ≥0∞) (hf : AEStronglyMeasurable f (metricVolume Γ h e)) :
    MemLp (fun q => f (e q)) r (ThinPartAmbientVolume.metricVolume Γ h) ↔ MemLp f r (metricVolume Γ h e) := by
  have hd := measurePreserving Γ h pr e ep sm hm
  rw [← hd.map_eq] at hf ⊢
  exact (memLp_map_measure_iff hf hd.aemeasurable).symm

/-- Actual scalar L2 pullback under the now-derived source Gram-volume law. -/
def scalarPull (u : Lp ℝ 2 (metricVolume Γ h e)) : ThinPartAmbientWeakGraph.Scalar Γ h :=
  Lp.compMeasurePreserving e (measurePreserving Γ h pr e ep sm hm) u

def scalarPush (u : ThinPartAmbientWeakGraph.Scalar Γ h) : Lp ℝ 2 (metricVolume Γ h e) :=
  Lp.compMeasurePreserving e.symm (inverse_measurePreserving Γ h pr e ep sm hm) u

theorem scalarPull_ae (u : Lp ℝ 2 (metricVolume Γ h e)) :
    ∀ᵐ q ∂ThinPartAmbientVolume.metricVolume Γ h, scalarPull Γ h pr e ep sm hm u q = u (e q) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving Γ h pr e ep sm hm)

theorem scalarPush_ae (u : ThinPartAmbientWeakGraph.Scalar Γ h) :
    ∀ᵐ y ∂metricVolume Γ h e, scalarPush Γ h pr e ep sm hm u y = u (e.symm y) :=
  Lp.coeFn_compMeasurePreserving u (inverse_measurePreserving Γ h pr e ep sm hm)

theorem scalarPush_pull (u : Lp ℝ 2 (metricVolume Γ h e)) :
    scalarPush Γ h pr e ep sm hm (scalarPull Γ h pr e ep sm hm u) = u := by
  apply Lp.ext
  filter_upwards [scalarPush_ae Γ h pr e ep sm hm (scalarPull Γ h pr e ep sm hm u),
    (inverse_measurePreserving Γ h pr e ep sm hm).quasiMeasurePreserving.ae
      (scalarPull_ae Γ h pr e ep sm hm u)] with y hy hz
  rw [hy,hz,e.apply_symm_apply]

theorem scalarPull_push (u : ThinPartAmbientWeakGraph.Scalar Γ h) :
    scalarPull Γ h pr e ep sm hm (scalarPush Γ h pr e ep sm hm u) = u := by
  apply Lp.ext
  filter_upwards [scalarPull_ae Γ h pr e ep sm hm (scalarPush Γ h pr e ep sm hm u),
    (measurePreserving Γ h pr e ep sm hm).quasiMeasurePreserving.ae
      (scalarPush_ae Γ h pr e ep sm hm u)] with q hq hz
  rw [hq,hz,e.symm_apply_apply]

/-- Full actual original-source scalar L2 and quotient scalar L2 are linearly isometric, in both directions. -/
def scalarL2Equiv : Lp ℝ 2 (metricVolume Γ h e) ≃ₗᵢ[ℝ] ThinPartAmbientWeakGraph.Scalar Γ h := by
  let L := Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ e (measurePreserving Γ h pr e ep sm hm)
  exact { toLinearEquiv := { L.toLinearMap with
    invFun := scalarPush Γ h pr e ep sm hm
    left_inv := scalarPush_pull Γ h pr e ep sm hm
    right_inv := scalarPull_push Γ h pr e ep sm hm }, norm_map' := L.norm_map }

end Measure
end Metric
end

/-- The differential-only full native source reconstruction supplies the actual volume adapter. -/
theorem constructed_measurePreserving {M : Type*} [PseudoEMetricSpace M] [ChartedSpace Plane M]
    [IsManifold P ω M] [RiemannianBundle (fun y : M => TangentSpace P y)] [MeasurableSpace M] [BorelSpace M]
    (pr : ℍ → M) (sm : IsLocalDiffeomorph C P ω pr)
    (hm : ∀ (z : ℍ) (v u : TangentSpace C z),
      @inner ℝ (TangentSpace P (pr z)) _ (mfderiv C P pr z v) (mfderiv C P pr z u) =
        upperMetric z (realTangent z v) (realTangent z u))
    (cov : IsCoveringMap pr) (surj : Function.Surjective pr) :
    let Γ := ThinPartAnalyticDeck.nativeGroup pr sm hm
    let h := ThinPartAnalyticDeck.native_localDisjoint pr sm hm cov surj
    let e := ThinPartAnalyticDeck.sourceHomeomorph pr sm hm cov surj
    MeasurePreserving e (ThinPartAmbientVolume.metricVolume Γ h) (metricVolume Γ h e) :=
  measurePreserving _ _ pr (ThinPartAnalyticDeck.sourceHomeomorph pr sm hm cov surj)
    (ThinPartAnalyticDeck.sourceHomeomorph_projection pr sm hm cov surj) sm hm

/-- Genuine original cyclic quotient Gram volume equals its previously constructed volume. -/
theorem genuine_cyclic_volume :
    let Γ := periodGroup 1
    let h := cyclic_localDisjoint 1
    let ha := ThinPartIsometryAnalytic.groups_analytic Γ
    letI := chartedSpace Γ h
    letI := analytic_manifold Γ h ha
    letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
    letI := ThinPartAmbientLengthMetric.emetric Γ h ha
    metricVolume Γ h (Homeomorph.refl (Ambient Γ)) = ThinPartAmbientVolume.metricVolume Γ h ∧
      Real.sqrt (chartGram Γ h (Homeomorph.refl (Ambient Γ)) UpperHalfPlane.I (0,0)).det = 1 := by
  dsimp only
  let Γ := periodGroup 1
  let h := cyclic_localDisjoint 1
  let ha := ThinPartIsometryAnalytic.groups_analytic Γ
  letI := chartedSpace Γ h
  letI := analytic_manifold Γ h ha
  letI : RiemannianBundle (fun q : Ambient Γ => TangentSpace P q) := ThinPartAmbientMetric.bundle Γ h ha
  letI := ThinPartAmbientLengthMetric.emetric Γ h ha
  let pr := ambientProjection Γ
  let e := Homeomorph.refl (Ambient Γ)
  let sm := ThinPartSmoothSource.projection_local_diffeomorph Γ h
  let hm := ThinPartAmbientMetric.installed_projection_inner Γ h ha
  constructor
  · have hh := map_metricVolume Γ h pr e (fun _ => rfl) sm hm
    change Measure.map id (ThinPartAmbientVolume.metricVolume Γ h) = _ at hh
    rw [Measure.map_id] at hh
    exact hh.symm
  · simpa using chart_density Γ h pr e (fun _ => rfl) sm hm UpperHalfPlane.I (0,0)

end Bolza.ThinPartSourceVolume
