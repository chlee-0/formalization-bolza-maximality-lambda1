/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveMetric
public import Bolza.LocalMaximalityVolumeDensity

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveVolume
open Topology Set MeasureTheory Bundle Complex
open scoped Manifold ContDiff ENNReal InnerProductSpace ComplexConjugate
open GluedCurve CurveAtlas LocalConformalFrame FrameChange
local notation "Ic" => 𝓘(ℝ,ℂ)

variable [g0 : RiemannianBundle (fun p : Space => TangentSpace Ic p)]

/-- Actual installed Gram form of an arbitrary parametrization, before any area identity. -/
def gram (g : RiemannianBundle (fun p : Space => TangentSpace Ic p))
    (F : ℂ → Space) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℝ := fun a b =>
  g.g.inner (F z) (mfderiv Ic Ic F z (Complex.orthonormalBasisOneI a))
    (mfderiv Ic Ic F z (Complex.orthonormalBasisOneI b))

def density (g : RiemannianBundle (fun p : Space => TangentSpace Ic p))
    (F : ℂ → Space) (z : ℂ) : ℝ := Real.sqrt (gram g F z).det

def coordinateVolume (g : RiemannianBundle (fun p : Space => TangentSpace Ic p))
    (c : OpenPartialHomeomorph Space ℂ) : Measure ℂ :=
  volume.withDensity (fun z => ENNReal.ofReal (density g c.symm z))

/-- Target-supported actual inverse-chart measure. -/
def chartMeasure (g : RiemannianBundle (fun p : Space => TangentSpace Ic p))
    (c : OpenPartialHomeomorph Space ℂ) : Measure Space :=
  Measure.map c.symm ((coordinateVolume g c).restrict c.target)

/-- Independent maximal-atlas volume of the installed metric. -/
def atlasVolume (g : RiemannianBundle (fun p : Space => TangentSpace Ic p)) : Measure Space :=
  ⨆ c : {c : OpenPartialHomeomorph Space ℂ // c ∈ IsManifold.maximalAtlas Ic ω Space},
    chartMeasure g c.val

def modelInput (j : Fin 2) (z : ℂ) : TangentBundle Ic ℂ :=
  ⟨z,Complex.orthonormalBasisOneI j⟩

theorem modelInput_continuous (j : Fin 2) : Continuous (modelInput j) := by
  exact (tangentBundleModelSpaceHomeomorph Ic).symm.continuous.comp
    (continuous_id.prodMk continuous_const)

theorem inverse_tangent_continuousOn (c : OpenPartialHomeomorph Space ℂ)
    (hc : c ∈ IsManifold.maximalAtlas Ic ω Space) (j : Fin 2) :
    ContinuousOn (fun z => tangentMap Ic Ic c.symm (modelInput j z)) c.target := by
  intro z hz
  have H : ContinuousAt (tangentMap Ic Ic c.symm) (modelInput j z) :=
    (contMDiffAt_symm_of_mem_maximalAtlas hc hz).continuousAt_tangentMap (by simp : (1:ℕ∞ω) ≤ ω)
  exact (H.comp (modelInput_continuous j).continuousAt).continuousWithinAt

section BaselineMeasurability
variable [IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace Ic p)]

theorem gram_entry_continuousOn (c : OpenPartialHomeomorph Space ℂ)
    (hc : c ∈ IsManifold.maximalAtlas Ic ω Space) (a b : Fin 2) :
    ContinuousOn (fun z => gram g0 c.symm z a b) c.target := by
  have hv : ContinuousOn (fun z => (⟨c.symm z,
      mfderiv Ic Ic c.symm z (Complex.orthonormalBasisOneI a)⟩ : TangentBundle Ic Space)) c.target :=
    inverse_tangent_continuousOn c hc a
  have hw : ContinuousOn (fun z => (⟨c.symm z,
      mfderiv Ic Ic c.symm z (Complex.orthonormalBasisOneI b)⟩ : TangentBundle Ic Space)) c.target :=
    inverse_tangent_continuousOn c hc b
  exact hv.inner_bundle hw

theorem density_continuousOn (c : OpenPartialHomeomorph Space ℂ)
    (hc : c ∈ IsManifold.maximalAtlas Ic ω Space) :
    ContinuousOn (density g0 c.symm) c.target := by
  have H : ContinuousOn (fun z => (gram g0 c.symm z).det) c.target := by
    simp only [Matrix.det_fin_two]
    exact ((gram_entry_continuousOn c hc 0 0).mul (gram_entry_continuousOn c hc 1 1)).sub
      ((gram_entry_continuousOn c hc 0 1).mul (gram_entry_continuousOn c hc 1 0))
  exact H.sqrt
end BaselineMeasurability

variable (mu : ∀ i k, FrameRegularity.Patch i k → ℂ)
  (hc : BeltramiEnergy.Compatible mu) (C : MeasurableFrame.Cover)
  (rho : ∀ i k, FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace Ic p), g0.g.inner p v w = assembledMetric C rho p v w)
  (phi : Space → ℝ) (hsmall : ∀ p, ‖BeltramiEnergy.selected C mu p‖ < 1)

/-- The relative area factor is fixed by the actual metric construction. -/
def areaRatio (p : Space) : ℝ :=
  LocalMaximalityCurveMetric.weight phi p * (1-‖BeltramiEnergy.selected C mu p‖^2)

include hsmall in
theorem areaRatio_pos (p : Space) : 0 < areaRatio mu C phi p :=
  mul_pos (Real.exp_pos _) (InverseMetric.denominator_pos _ (hsmall p))

include hr hbase in
/-- Two arbitrary actual tangent vectors retain the exact Gram determinant ratio. -/
theorem tangent_gram_det (p : Space) (v : Fin 2 → TangentSpace Ic p) :
    Matrix.det (fun a b : Fin 2 =>
      (LocalMaximalityCurveMetric.bundle mu hc C phi hsmall).g.inner p (v a) (v b)) =
    (areaRatio mu C phi p)^2 * Matrix.det (fun a b : Fin 2 => g0.g.inner p (v a) (v b)) := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  have Hh (a b : Fin 2) :=
    LocalMaximalityCurveMetric.chart_inner (g0 := g0) mu hc C rho hr hbase phi hsmall i k p hp (v a) (v b)
  have H0 (a b : Fin 2) : g0.g.inner p (v a) (v b) =
      rho i k ⟨p,hp⟩ * inner ℝ (coordinates i k p hp (v a)) (coordinates i k p hp (v b)) := by
    rw [hbase,assembledMetric_in_chart C rho hr i k p hp,metric_apply]
  change Matrix.det (fun a b => (letI := LocalMaximalityCurveMetric.bundle mu hc C phi hsmall;
    inner ℝ (v a) (v b))) = _
  simp_rw [Hh,H0]
  unfold areaRatio
  rw [BeltramiEnergy.selected_norm_in_chart C mu hc i k p hp]
  exact LocalMaximalityVolumeDensity.complex_gram_scale (mu i k ⟨p,hp⟩)
    (LocalMaximalityCurveMetric.weight phi p) (rho i k ⟨p,hp⟩) (fun a => coordinates i k p hp (v a))

include hr hbase in
/-- Arbitrary parametrizations inherit the ratio without a differentiability premise. -/
theorem density_scale (F : ℂ → Space) (z : ℂ) :
    density (LocalMaximalityCurveMetric.bundle mu hc C phi hsmall) F z =
      areaRatio mu C phi (F z) * density g0 F z := by
  unfold density gram
  rw [tangent_gram_det (g0 := g0) mu hc C rho hr hbase phi hsmall]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (areaRatio_pos mu C phi hsmall (F z)).le]

variable [IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace Ic p)]
include hr hbase in
/-- Only the baseline needs continuity; the positive relative density is assumed measurable. -/
theorem chartMeasure_scale (hmeas : Measurable (areaRatio mu C phi))
    (c : OpenPartialHomeomorph Space ℂ) (hchart : c ∈ IsManifold.maximalAtlas Ic ω Space) :
    chartMeasure (LocalMaximalityCurveMetric.bundle mu hc C phi hsmall) c =
      (chartMeasure g0 c).withDensity (fun p => ENNReal.ofReal (areaRatio mu C phi p)) := by
  unfold chartMeasure coordinateVolume
  apply LocalMaximalityVolumeDensity.supported_density volume c.target c.open_target.measurableSet c.symm
    (c.continuousOn_symm.aemeasurable c.open_target.measurableSet)
    (fun p => ENNReal.ofReal (areaRatio mu C phi p)) (ENNReal.measurable_ofReal.comp hmeas)
  · exact (ENNReal.continuous_ofReal.comp_continuousOn (density_continuousOn c hchart)).aemeasurable
      c.open_target.measurableSet
  · intro z hz
    rw [density_scale mu hc C rho hr hbase phi hsmall,ENNReal.ofReal_mul (areaRatio_pos mu C phi hsmall _).le]
    exact mul_comm _ _

include hr hbase in
/-- Actual maximal-atlas volume equality is derived from the installed Gram forms. -/
theorem atlasVolume_scale (hmeas : Measurable (areaRatio mu C phi)) :
    atlasVolume (LocalMaximalityCurveMetric.bundle mu hc C phi hsmall) =
      (atlasVolume g0).withDensity (fun p => ENNReal.ofReal (areaRatio mu C phi p)) := by
  unfold atlasVolume
  rw [LocalMaximalityVolumeDensity.density_iSup
    (fun p : Space => ENNReal.ofReal (areaRatio mu C phi p)) (ENNReal.measurable_ofReal.comp hmeas)
    (fun p => ne_of_gt (ENNReal.ofReal_pos.mpr (areaRatio_pos mu C phi hsmall p)))
    (fun _ => ENNReal.ofReal_ne_top)]
  apply iSup_congr
  intro c
  exact chartMeasure_scale mu hc C rho hr hbase phi hsmall hmeas c.val c.property

end Bolza.LocalMaximalityCurveVolume
