/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveGaugeOutput
public import Bolza.LocalMaximalityCurveUnscaledMetric
public import Bolza.LocalMaximalityGaugeMetric
public import Bolza.LocalMaximalityGaugeCurvature
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveCurvature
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
/-- Retain ONE actual admitted gauge, derive raw conjugacy, then conditionally identify
actual unscaled Levi-Civita curvature on the proved smooth-chart-input domain.
Baseline connection/curvature are captured before installing the unscaled metric. -/
theorem curvature_transport :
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
  let curv0 := ThinPartConnectionTransport.curvature Space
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
    (∀ (i : Bool) (k : Kind) (f : ℂ → ℂ),ContDiffOn ℝ ∞ f (chart i k).target →
      ∀ p∈(chart i k).source,∀ (Y : (q : Space) → TangentSpace P q),
        MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
        MDifferentiableAt P (P).tangent (fun q => (⟨q,
          ThinPartConnectionTransport.connection Space
            (fun r => A r (field (chart i k) (f ((chart i k) r)) r)) q (Y q)⟩ : TangentBundle P Space)) p ∧
        MDifferentiableAt P (P).tangent (fun q => (⟨q,
          cov (fun r => field (chart i k) (f ((chart i k) r)) r) q (Y q)⟩ : TangentBundle P Space)) p) ∧
    (∀ (i : Bool) (k : Kind) (f : ℂ → ℂ),ContDiffOn ℝ ∞ f (chart i k).target →
      ∀ p∈(chart i k).source,∀ (X Y : (q : Space) → TangentSpace P q),
        MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P Space)) p →
        MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
        let Z := fun r => field (chart i k) (f ((chart i k) r)) r
        cov (fun q => cov Z q (Y q)) p (X p)-cov (fun q => cov Z q (X q)) p (Y p)-
          cov Z p (VectorField.mlieBracket P X Y p)=
            (A p).symm (curv0 X Y (fun q => A q (Z q)) p)) ∧
    ∃ hreg : letI := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
        IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p),
      letI := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
      letI := hreg
      cov.IsMetricCompatible ∧
      ∀ (hhol : ∀ (i : Bool) (k : Kind), DifferentiableOn ℂ
        (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
          conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target),
        cov.IsLeviCivitaConnection ∧
        (∀ (U : (q : Space) → TangentSpace P q) (p : Space),
          MDifferentiableAt P (P).tangent (fun q => (⟨q,U q⟩ : TangentBundle P Space)) p →
          cov U p=ThinPartConnectionTransport.connection Space U p) ∧
        ∀ (i : Bool) (k : Kind) (f : ℂ → ℂ),ContDiffOn ℝ ∞ f (chart i k).target →
          ∀ p∈(chart i k).source,∀ (X Y : (q : Space) → TangentSpace P q),
            MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P Space)) p →
            MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
            let Z := fun r => field (chart i k) (f ((chart i k) r)) r
            ThinPartConnectionTransport.curvature Space X Y Z p=
              (A p).symm (curv0 X Y (fun q => A q (Z q)) p) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let gR0 := LocalMaximalityModelMetric.bundle (gC := g0)
  letI := gR0
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
  let hreg0 : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤ω by simp)
  letI := hreg0
  let B := realTensor mu hc cover
  let A := realDistortion mu hc cover hsmall
  let curv0 := ThinPartConnectionTransport.curvature Space
  obtain ⟨hB,hEval,hTor,hZero,hInner⟩ := LocalMaximalityCurveGaugeOutput.inner_transport (g0 := g0)
    mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh
  let cov := LocalMaximalityGaugeConnection.gauge B A hB
  have hA := LocalMaximalityCurveTensorDifferentiable.distortion_add mu hc cover hsmall
  have hNear (i : Bool) (k : Kind) (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f (chart i k).target)
      (p : Space) (hp : p∈(chart i k).source) :
      ∀ᶠ q in 𝓝 p,MDifferentiableAt P (P).tangent
        (fun r => (⟨r,field (chart i k) (f ((chart i k) r)) r⟩ : TangentBundle P Space)) q := by
    let c := chart i k
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    exact (LocalMaximalityChartAction.variable_field_regular c (chart_mem i k)
      (fun r => f (c r)) q hq
      (((hf _ (c.map_source hq)).contDiffAt (c.open_target.mem_nhds (c.map_source hq))).contMDiffAt.comp q
        ((chart_regular c (chart_mem i k) q hq).of_le (by simp)))).mdifferentiableAt (by simp)
  have hRaw (i : Bool) (k : Kind) (f : ℂ → ℂ) (hf : ContDiffOn ℝ ∞ f (chart i k).target)
      (p : Space) (hp : p∈(chart i k).source) (X Y : (q : Space) → TangentSpace P q)
      (hX : MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P Space)) p)
      (hY : MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p) :
      let Z := fun r => field (chart i k) (f ((chart i k) r)) r
      cov (fun q => cov Z q (Y q)) p (X p)-cov (fun q => cov Z q (X q)) p (Y p)-
        cov Z p (VectorField.mlieBracket P X Y p)=
          (A p).symm (curv0 X Y (fun q => A q (Z q)) p) := by
    have hy := hInner i k f hf p hp Y hY
    have hx := hInner i k f hf p hp X hX
    exact LocalMaximalityGaugeCurvature.conjugacy B A hB hA X Y _ p
      (hNear i k f hf p hp) hy.1 hx.1 hy.2 hx.2
  let gh := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
  have hreg : letI := gh
      IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) := by
    letI := gh
    letI := LocalMaximalityCurveUnscaledMetric.unscaled_smooth (g0 := g0)
      mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh
    exact IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤∞ by simp)
  have hPair := LocalMaximalityCurveUnscaledMetric.unscaled_pairing (g0 := g0) mu hc cover hsmall
  have hComp : letI := gh; letI := hreg; cov.IsMetricCompatible :=
    LocalMaximalityGaugeMetric.compatible (g := gR0) (hg := hreg0) B A hB hA gh hreg hPair
  dsimp only
  refine ⟨hB,hEval,hTor,hZero,hInner,hRaw,hreg,?_⟩
  letI := gh
  letI := hreg
  refine ⟨hComp,?_⟩
  intro hhol
  have hLC := LocalMaximalityGaugeMetric.leviCivita (g := gR0) (hg := hreg0)
    B A hB hA gh hreg hPair (hZero hhol)
  refine ⟨hLC.1,hLC.2,?_⟩
  intro i k f hf p hp X Y hX hY
  have hy := hInner i k f hf p hp Y hY
  have hx := hInner i k f hf p hp X hX
  have he := LocalMaximalityGaugeCurvature.installed_curvature cov hLC.1 X Y _ p
    (hNear i k f hf p hp) hy.2 hx.2
  exact he.trans (hRaw i k f hf p hp X Y hX hY)
end Bolza.LocalMaximalityCurveCurvature
run_cmd do
  let n := ``Bolza.LocalMaximalityCurveCurvature.curvature_transport
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
