/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveGauge
public import Bolza.LocalMaximalityCurveInverseGerm
public import Bolza.LocalMaximalityCurveChartConnection
public import Bolza.LocalMaximalityChartConnectionOutput
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveGaugeOutput
open Topology Set Filter Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityChartFields LocalMaximalityCurveTensorAction
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "T" => LocalMaximalityModelMetric.tangentEquiv
variable (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
  (phi : Space → ℝ) (hsmall : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1)

variable (Γ0 Γh : Subgroup (ℍ ≃ᵢ ℍ)) (pr0 prh : ℍ → Space)
  (e0 : Ambient Γ0 ≃ₜ Space) (eh : Ambient Γh ≃ₜ Space)
  (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z)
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
include phi hc hr hbase hsmall ep0 eph sm0 smh hg0 hgh in
/-- Retain ONE old gauge and derive actual inner-output admission on smooth chart inputs.
Only the direction needs pointwise differentiability. Holomorphicity remains
confined to the retained zero-torsion clause. No inner admission is supplied. -/
theorem inner_transport :
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤ω by simp)
  let B := realTensor mu hc cover
  let A := realDistortion mu hc cover hsmall
  ∃ hB : ∀ (p : Space) (Y : (q : Space) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,B q (Y q)⟩ : TangentBundle P Space)) p,
    let cov := LocalMaximalityGaugeConnection.gauge B A hB
    (∀ (Y : (q : Space) → TangentSpace P q) (p : Space),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
      cov Y p=(A p).symm.toContinuousLinearMap.comp
        (ThinPartConnectionTransport.connection Space (fun q => A q (Y q)) p)) ∧
    (∀ (X Y : (q : Space) → TangentSpace P q) (p : Space),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P Space)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
      cov.torsion p (X p) (Y p)=
        (A p).symm (((LocalMaximalityTensorDerivative.fiber B p (hB p)).flip-
          LocalMaximalityTensorDerivative.fiber B p (hB p)) (X p) (Y p))) ∧
    (∀ (hhol : ∀ (i : Bool) (k : Kind), DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target),
      cov.torsion=0) ∧
    ∀ (i : Bool) (k : Kind) (f : ℂ → ℂ),ContDiffOn ℝ ∞ f (chart i k).target →
      ∀ p∈(chart i k).source,∀ (Y : (q : Space) → TangentSpace P q),
        MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
        MDifferentiableAt P (P).tangent (fun q => (⟨q,
          ThinPartConnectionTransport.connection Space
            (fun r => A r (field (chart i k) (f ((chart i k) r)) r)) q (Y q)⟩ : TangentBundle P Space)) p ∧
        MDifferentiableAt P (P).tangent (fun q => (⟨q,
          cov (fun r => field (chart i k) (f ((chart i k) r)) r) q (Y q)⟩ : TangentBundle P Space)) p := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
  let hreg : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤ω by simp)
  letI := hreg
  let B := realTensor mu hc cover
  let A := realDistortion mu hc cover hsmall
  obtain ⟨hB,hEval,hTor,hZero⟩ := LocalMaximalityCurveGauge.gauge_transport (g0 := g0)
    mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh
  let cov := LocalMaximalityGaugeConnection.gauge B A hB
  dsimp only
  refine ⟨hB,hEval,hTor,hZero,?_⟩
  intro i k f hf p hp Y hY
  let c := chart i k
  let m := LocalMaximalityCurveMu.chartValue mu i k
  let F := fun z => f z+m z*conj (f z)
  have hm := LocalMaximalityCurveMu.mu_smooth (g0 := g0) mu hc cover rho hr hbase phi hsmall
    Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh i k
  have hF : ContDiffOn ℝ ∞ F c.target :=
    hf.add (hm.mul (Complex.conjCLE.contDiff.comp_contDiffOn hf))
  have hC := LocalMaximalityCurveChartConnection.coordinate_connection (g0 := g0)
    cover rho hr hbase Γ0 pr0 e0 ep0 sm0 hg0 i k
  have hW0 := LocalMaximalityChartConnectionOutput.chart_output_regular hreg c (chart_mem i k)
    (LocalMaximalityCurveRho.coordinate (g0 := g0) i k) hC.1 hC.2.1 hC.2.2.2.2.1
    F hF p hp Y hY
  have he (q : Space) (hq : q∈c.source) :
      A q (field c (f (c q)) q)=field c (F (c q)) q := by
    have hval : m (c q)=mu i k ⟨q,hq⟩ := by
      change LocalMaximalityCurveMu.chartValue mu i k (c q)=_
      rw [LocalMaximalityCurveMu.chartValue,dif_pos (c.map_source hq)]
      change mu i k ⟨c.symm (c q),c.map_target (c.map_source hq)⟩=_
      simp only [c.left_inv hq]
    change realDistortion mu hc cover hsmall q (field c (f (c q)) q)=_
    rw [LocalMaximalityCurveTensorAction.distortion_field mu hc cover hsmall i k q hq]
    dsimp only [F]
    rw [hval]
  have hW : MDifferentiableAt P (P).tangent (fun q => (⟨q,
      ThinPartConnectionTransport.connection Space
        (fun r => A r (field c (f (c r)) r)) q (Y q)⟩ : TangentBundle P Space)) p := by
    apply hW0.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    apply congrArg (fun w : TangentSpace P q => (⟨q,w⟩ : TangentBundle P Space))
    have hZ := (LocalMaximalityChartAction.variable_field_regular c (chart_mem i k)
      (fun r => F (c r)) q hq
      (((hF _ (c.map_source hq)).contDiffAt (c.open_target.mem_nhds (c.map_source hq))).contMDiffAt.comp q
        ((chart_regular c (chart_mem i k) q hq).of_le (by simp)))).mdifferentiableAt (by simp)
    have hEq : ∀ᶠ r in 𝓝 q,field c (F (c r)) r=A r (field c (f (c r)) r) := by
      filter_upwards [c.open_source.mem_nhds hq] with r hr
      exact (he r hr).symm
    exact congrArg (fun L => L (Y q)) (ThinPartCurvatureLocality.connection_germ hZ hEq).symm
  refine ⟨hW,?_⟩
  have hInv := LocalMaximalityCurveInverseGerm.inverse_differentiable (g0 := g0)
    mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh p
    (fun q => ThinPartConnectionTransport.connection Space
      (fun r => A r (field c (f (c r)) r)) q (Y q)) hW
  apply hInv.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  apply congrArg (fun w : TangentSpace P q => (⟨q,w⟩ : TangentBundle P Space))
  have hZ := (LocalMaximalityChartAction.variable_field_regular c (chart_mem i k)
    (fun r => f (c r)) q hq
    (((hf _ (c.map_source hq)).contDiffAt (c.open_target.mem_nhds (c.map_source hq))).contMDiffAt.comp q
      ((chart_regular c (chart_mem i k) q hq).of_le (by simp)))).mdifferentiableAt (by simp)
  exact congrArg (fun L => L (Y q)) (hEval _ q hZ)
end Bolza.LocalMaximalityCurveGaugeOutput
run_cmd do
  let n := ``Bolza.LocalMaximalityCurveGaugeOutput.inner_transport
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
