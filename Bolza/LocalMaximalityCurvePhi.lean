/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveDensityRegularity
public import Bolza.LocalMaximalitySourceSmoothDensity
public import Bolza.LocalMaximalityConformalAlgebra
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurvePhi
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set Bundle
open scoped Manifold ContDiff UpperHalfPlane
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
  (phi : Space → ℝ) (hsmall : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1)
local notation "gH" => LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall
variable
  (pr0 prh : ℍ → Space)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω pr0)
  (smh : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω prh)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace C z),g0.g.inner (pr0 z)
    (mfderiv C C pr0 z v) (mfderiv C C pr0 z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (hgh : ∀ (z : ℍ) (v w : TangentSpace C z),
    (LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall).g.inner (prh z)
    (mfderiv C C prh z v) (mfderiv C C prh z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))

include hc hr hbase in
/-- An actual baseline orthonormal pair computes the constructed metric trace. -/
theorem orthonormal_trace (p : Space) (v w : TangentSpace C p)
    (hv : g0.g.inner p v v=1) (hw : g0.g.inner p w w=1)
    (ho : g0.g.inner p v w=0) :
    (gH).g.inner p v v+(gH).g.inner p w w=
      2*Real.exp (2*phi p)*(1+‖BeltramiEnergy.selected cover mu p‖^2) := by
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  have hb (a b : TangentSpace C p) : g0.g.inner p a b=
      rho i k ⟨p,hp⟩*inner ℝ (LocalConformalFrame.coordinates i k p hp a)
        (LocalConformalFrame.coordinates i k p hp b) := by
    rw [hbase,FrameChange.assembledMetric_in_chart cover rho hr i k p hp,
      LocalConformalFrame.metric_apply]
  rw [hb] at hv hw ho
  have hn : rho i k ⟨p,hp⟩≠0 := by
    intro hz
    rw [hz,zero_mul] at hv
    norm_num at hv
  have he := mul_left_cancel₀ hn (hv.trans hw.symm)
  have hz := (mul_eq_zero.mp ho).resolve_left hn
  change (letI := gH; inner ℝ v v)+(letI := gH; inner ℝ w w)=_
  rw [LocalMaximalityCurveMetric.chart_inner (g0 := g0) mu hc cover rho hr hbase phi hsmall i k p hp,
    LocalMaximalityCurveMetric.chart_inner (g0 := g0) mu hc cover rho hr hbase phi hsmall i k p hp,
    BeltramiEnergy.selected_norm_in_chart cover mu hc i k p hp]
  rw [← mul_add,LocalMaximalityConformalAlgebra.distortion_pair _ _ _ he hz]
  calc
    _ = LocalMaximalityCurveMetric.weight phi p*(1+‖mu i k ⟨p,hp⟩‖^2)*
        (rho i k ⟨p,hp⟩*inner ℝ (LocalConformalFrame.coordinates i k p hp v)
          (LocalConformalFrame.coordinates i k p hp v)+
         rho i k ⟨p,hp⟩*inner ℝ (LocalConformalFrame.coordinates i k p hp w)
          (LocalConformalFrame.coordinates i k p hp w)) := by ring
    _ = _ := by rw [hv,hw]; dsimp [LocalMaximalityCurveMetric.weight]; ring


include hc hr hbase sm0 hg0 in
/-- The actual baseline Fermi derivative fixes the trace axis and its scale. -/
theorem fermi_trace (p : Plane) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    let f := pr0 ∘ lift 1
    let gh := LocalMaximalityModelMetric.bundle (gC := gH)
    gh.g.inner (f p)
      (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector 0))
      (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector 0))+
    gh.g.inner (f p)
      (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector 1))
      (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector 1))/(Real.cosh p.1)^2 =
      2*Real.exp (2*phi (f p))*(1+‖BeltramiEnergy.selected cover mu (f p)‖^2) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let f := pr0 ∘ lift 1
  let gR0 := LocalMaximalityModelMetric.bundle (gC := g0)
  let gRh := LocalMaximalityModelMetric.bundle (gC := gH)
  let d := fun i : Fin 2 => mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector i)
  let v := fun i : Fin 2 => LocalMaximalityModelMetric.tangentEquiv (f p) (d i)
  have hb (i j : Fin 2) : g0.g.inner (f p) (v i) (v j)=
      ThinPartFermiCurvature.metric p (ThinPartFermiMetricVolume.coordinateVector i)
        (ThinPartFermiMetricVolume.coordinateVector j) := by
    change gR0.g.inner (f p) (d i) (d j)=_
    exact @ThinPartSourceMetricRegularity.cover_pairing Space _ _ _ gR0 pr0 sm0
      (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0) p _ _
  have hv : g0.g.inner (f p) (v 0) (v 0)=1 := by
    rw [hb]
    norm_num [ThinPartFermiCurvature.metric,ThinPartFermiMetricVolume.coordinateVector,
      ThinPartCollarCylinder.metric]
  have hw : g0.g.inner (f p) (v 1) (v 1)=(Real.cosh p.1)^2 := by
    rw [hb]
    norm_num [ThinPartFermiCurvature.metric,ThinPartFermiMetricVolume.coordinateVector,
      ThinPartCollarCylinder.metric]
  have ho : g0.g.inner (f p) (v 0) (v 1)=0 := by
    rw [hb]
    norm_num [ThinPartFermiCurvature.metric,ThinPartFermiMetricVolume.coordinateVector,
      ThinPartCollarCylinder.metric]
  have hcn := (Real.cosh_pos p.1).ne'
  have hw' : g0.g.inner (f p) ((Real.cosh p.1)⁻¹ • v 1)
      ((Real.cosh p.1)⁻¹ • v 1)=1 := by
    simp only [map_smul,IsSMulApply.smul_apply,smul_eq_mul,hw]
    field_simp [hcn]
  have ho' : g0.g.inner (f p) (v 0) ((Real.cosh p.1)⁻¹ • v 1)=0 := by
    simp only [map_smul,smul_eq_mul,ho,mul_zero]
  have H := orthonormal_trace (g0 := g0) mu hc cover rho hr hbase phi hsmall (f p)
    (v 0) ((Real.cosh p.1)⁻¹ • v 1) hv hw' ho'
  change gRh.g.inner (f p) (d 0) (d 0)+gRh.g.inner (f p) (d 1) (d 1)/(Real.cosh p.1)^2=_
  change (gH).g.inner (f p) (v 0) (v 0)+(gH).g.inner (f p) (v 1) (v 1)/(Real.cosh p.1)^2=_
  convert H using 1
  simp only [map_smul,IsSMulApply.smul_apply,smul_eq_mul]
  field_simp [hcn] <;> ring

include hc hr hbase hsmall sm0 smh hg0 hgh in
/-- Actual two-cover metrics force smoothness of the literal conformal factor. -/
theorem phi_smooth (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    ContMDiff P IR ∞ phi := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let f := pr0 ∘ lift 1
  let gR0 := LocalMaximalityModelMetric.bundle (gC := g0)
  let gRh := LocalMaximalityModelMetric.bundle (gC := gH)
  have h0 := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0
  have hh := LocalMaximalityCurveDensityRegularity.cover_isometry gH prh smh hgh
  have sm : IsLocalDiffeomorph P P ω f := ThinPartSourceMetricRegularity.cover_local pr0 sm0
  have sf : Function.Surjective f := sp0.comp (ThinPartFermi.homeomorph 1 one_ne_zero).surjective
  letI := gRh
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hh sph
  let G := fun p => ThinPartSourceChartGram.gram f p
  have hG (i j : Fin 2) : ContDiff ℝ ∞ (fun p => G p i j) :=
    LocalMaximalitySourceSmoothDensity.gram_entry_smooth f sm.contMDiff i j
  refine LocalMaximalitySourceSmoothDensity.phi_descent f sm sf phi
    (fun q => ‖BeltramiEnergy.selected cover mu q‖^2)
    (fun q => sub_pos.mp (InverseMetric.denominator_pos _ (hsmall q))) G hG ?_ ?_
  · intro p
    have H := LocalMaximalityCurveVolume.tangent_gram_det (g0 := g0) mu hc cover rho hr hbase
      phi hsmall (f p) (fun i => LocalMaximalityModelMetric.tangentEquiv (f p)
        (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector i)))
    change (G p).det= (LocalMaximalityCurveVolume.areaRatio mu cover phi (f p))^2*
      Matrix.det (fun i j => gR0.g.inner (f p)
        (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector i))
        (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector j))) at H
    rw [H]
    congr 1
    have hb (i j : Fin 2) : gR0.g.inner (f p)
        (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector i))
        (mfderiv P P f p (ThinPartFermiMetricVolume.coordinateVector j)) =
        ThinPartFermiCurvature.metric p (ThinPartFermiMetricVolume.coordinateVector i)
          (ThinPartFermiMetricVolume.coordinateVector j) :=
      @ThinPartSourceMetricRegularity.cover_pairing Space _ _ _ gR0 pr0 sm0 h0 p _ _
    simp_rw [hb]
    norm_num [Matrix.det_fin_two,ThinPartFermiCurvature.metric,
      ThinPartFermiMetricVolume.coordinateVector,ThinPartCollarCylinder.metric]
  · exact fermi_trace (g0 := g0) mu hc cover rho hr hbase phi hsmall pr0 sm0 hg0

end Bolza.LocalMaximalityCurvePhi

run_cmd do
  for name in [``Bolza.LocalMaximalityCurvePhi.orthonormal_trace,
      ``Bolza.LocalMaximalityCurvePhi.fermi_trace,
      ``Bolza.LocalMaximalityCurvePhi.phi_smooth] do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry then Lean.throwError m!"{name}: recovery in theorem type"
    match info with
    | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
    | _ => Lean.throwError m!"{name}: expected theorem"
