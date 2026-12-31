/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveUnscaledMetric
public import Bolza.LocalMaximalityConformalConnection
public import Bolza.LocalMaximalityChartHessian
public import Bolza.LocalMaximalityConformalOutput
public import Bolza.LocalMaximalityCurveHessian
public import Bolza.LocalMaximalityCurveGaussian
public import Bolza.LocalMaximalityCurveConformal
public import Bolza.ThinPartSourceSmooth
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveConformalOutput
open Topology Set Filter Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts

local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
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
variable (hh : LocalDisjoint Γh)
open LocalMaximalityChartFields LocalMaximalityCurveTensorAction
include phi hc hr hbase hsmall ep0 eph sm0 smh hg0 hgh in
/-- Retain the existing conformal/Hessian witness and derive the actual inner target domain from ONE prior Gaussian/gauge witness. -/
theorem target_inner_transport :
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let GH := LocalMaximalityModelMetric.bundle (gC :=
    LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall)
  let GU := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
  ∃ hT : letI := GH;IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p),
  ∃ hU : letI := GU;IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p),
    letI := GH
    letI := hT
    let V : (p : Space) → TangentSpace P p := ThinPartSourceSmooth.gradient Γh hh eh phi
    let q := fun p => Real.exp (2*phi p)
    let ell := mvfderiv P phi
    let G : (p : Space) → TangentSpace P p := fun p => q p • V p
    ContMDiff P (P).tangent 1 (fun p => (⟨p,V p⟩ : TangentBundle P Space)) ∧
    ContMDiff P (P).tangent 1 (fun p => (⟨p,G p⟩ : TangentBundle P Space)) ∧
    (∀ p U,GU.g.inner p (G p) U=ell p U) ∧
    letI := GU
    letI := hU
    let covU := ThinPartConnectionTransport.connection Space
    let corr := fun p => LocalMaximalityConformalCorrection.correction (ell p) (G p)
    let cov := LocalMaximalityConformalConnection.conformal ell G
    letI := GH
    letI := hT
    cov.IsMetricCompatible ∧ cov.torsion=0 ∧ cov.IsLeviCivitaConnection ∧
    (∀ (Y : (p : Space) → TangentSpace P p) (p : Space),
      MDifferentiableAt P (P).tangent (fun r => (⟨r,Y r⟩ : TangentBundle P Space)) p →
      cov Y p=ThinPartConnectionTransport.connection Space Y p) ∧
    (∀ (Y : (p : Space) → TangentSpace P p) (p : Space),
      MDifferentiableAt P (P).tangent (fun r => (⟨r,Y r⟩ : TangentBundle P Space)) p →
      ∀ X : TangentSpace P p,
        ThinPartConnectionTransport.connection Space Y p X=covU Y p X+
          (ell p X • Y p+ell p (Y p) • X-GU.g.inner p (Y p) X • G p)) ∧
    (∀ p,LinearMap.trace ℝ (TangentSpace P p) (covU G p).toLinearMap=
      q p*LinearMap.trace ℝ (TangentSpace P p) (ThinPartConnectionTransport.connection Space V p).toLinearMap) ∧
    (∀ p,LinearMap.trace ℝ (TangentSpace P p) (covU G p).toLinearMap=
      -q p*ThinPartSourceSmooth.laplacian Γh hh eh phi p) ∧
    (∀ (i : Bool) (k : Kind) (p : Space),p∈(chart i k).source → ∀ v w : ℂ,
      GU.g.inner p (covU G p (LocalMaximalityChartFields.field (chart i k) v p))
        (LocalMaximalityChartFields.field (chart i k) w p)=
      GU.g.inner p (covU G p (LocalMaximalityChartFields.field (chart i k) w p))
        (LocalMaximalityChartFields.field (chart i k) v p)) ∧
    (∀ (hhol : ∀ (i : Bool) (k : Kind),DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target),
      ∀ (i : Bool) (k : Kind) (f : ℂ → ℂ),ContDiffOn ℝ ∞ f (chart i k).target →
        ∀ p∈(chart i k).source,∀ (Y : (q : Space) → TangentSpace P q),
          MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
          let Z : (q : Space) → TangentSpace P q := fun r => field (chart i k) (f ((chart i k) r)) r
          MDifferentiableAt P (P).tangent
            (fun q => (⟨q,covU Z q (Y q)⟩ : TangentBundle P Space)) p ∧
          MDifferentiableAt P (P).tangent
            (fun q => (⟨q,corr q (Z q) (Y q)⟩ : TangentBundle P Space)) p ∧
          MDifferentiableAt P (P).tangent
            (fun q => (⟨q,ThinPartConnectionTransport.connection Space Z q (Y q)⟩ : TangentBundle P Space)) p) := by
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
  obtain ⟨hB,hEval0,hTor0,hZero0,hInner0,hRaw0,hregHat,hComp0,hHol0⟩ :=
    LocalMaximalityCurveGaussian.gaussian_transport (g0 := g0)
      mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh
  let covHat := LocalMaximalityGaugeConnection.gauge B A hB
  let GH := LocalMaximalityModelMetric.bundle (gC :=
    LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall)
  let GU := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
  obtain ⟨hT,hU,hOld⟩ := LocalMaximalityCurveHessian.Hessian_transport (g0 := g0)
    mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh hh
  dsimp only
  refine ⟨hT,hU,?_⟩
  letI := GH
  letI := hT
  let V : (p : Space) → TangentSpace P p := ThinPartSourceSmooth.gradient Γh hh eh phi
  let q := fun p => Real.exp (2*phi p)
  let ell := mvfderiv P phi
  let G : (p : Space) → TangentSpace P p := fun p => q p • V p
  let covH := ThinPartConnectionTransport.connection Space
  rcases hOld with ⟨hV,hG,hGP,hMetric,hTor,hLC,hEq,hEval,hTrace,hLap,hHess⟩
  refine ⟨hV,hG,hGP,?_⟩
  letI := GU
  letI := hU
  let covU := ThinPartConnectionTransport.connection Space
  let corr := fun p => LocalMaximalityConformalCorrection.correction (ell p) (G p)
  let cov := LocalMaximalityConformalConnection.conformal ell G
  refine ⟨hMetric,hTor,hLC,hEq,hEval,hTrace,hLap,hHess,?_⟩
  intro hhol i k f hf p hp Y hY
  let c := chart i k
  let Z : (q : Space) → TangentSpace P q := fun r => field c (f (c r)) r
  have hZ (r : Space) (hr : r∈c.source) :
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Z q⟩ : TangentBundle P Space)) r := by
    exact (LocalMaximalityChartAction.variable_field_regular c (chart_mem i k)
      (fun q => f (c q)) r hr
      (((hf _ (c.map_source hr)).contDiffAt (c.open_target.mem_nhds (c.map_source hr))).contMDiffAt.comp r
        ((chart_regular c (chart_mem i k) r hr).of_le (by simp)))).mdifferentiableAt (by simp)
  obtain ⟨hHatLC,hHatEq,hHatCurv,hGauss⟩ := hHol0 hhol
  have hInnerHat := (hInner0 i k f hf p hp Y hY).2
  have hInnerU : MDifferentiableAt P (P).tangent
      (fun r => (⟨r,covU Z r (Y r)⟩ : TangentBundle P Space)) p := by
    apply hInnerHat.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hp] with r hr
    apply congrArg (fun U : TangentSpace P r => (⟨r,U⟩ : TangentBundle P Space))
    exact (congrArg (fun L => L (Y r)) (hHatEq Z r (hZ r hr))).symm
  have hCorr := LocalMaximalityConformalOutput.correction_regular ell G hGP Y Z p
    (hG.mdifferentiable (by simp) p) hY (hZ p hp)
  have hConstructed := LocalMaximalityConformalOutput.constructed_inner_regular ell G hGP Y Z p
    (hG.mdifferentiable (by simp) p) hY (hZ p hp) hInnerU
  have hTarget : MDifferentiableAt P (P).tangent
      (fun r => (⟨r,covH Z r (Y r)⟩ : TangentBundle P Space)) p := by
    apply hConstructed.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hp] with r hr
    apply congrArg (fun U : TangentSpace P r => (⟨r,U⟩ : TangentBundle P Space))
    exact (congrArg (fun L => L (Y r)) (hEq Z r (hZ r hr))).symm
  exact ⟨hInnerU,hCorr,hTarget⟩
end Bolza.LocalMaximalityCurveConformalOutput
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityCurveConformalOutput.target_inner_transport
  if i.type.hasSorry then Lean.throwError "recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "recovery in body"
