/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveUnscaledMetric
public import Bolza.LocalMaximalityConformalConnection
public import Bolza.LocalMaximalityChartHessian
public import Bolza.LocalMaximalityCurveConformal
public import Bolza.ThinPartSourceSmooth
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveHessian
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
include phi hc hr hbase hsmall ep0 eph sm0 smh hg0 hgh in
/-- Retain the actual conformal connection, gradient and trace witness, and derive literal Hessian symmetry. -/
theorem Hessian_transport :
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
        (LocalMaximalityChartFields.field (chart i k) v p)) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let GH := LocalMaximalityModelMetric.bundle (gC :=
    LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall)
  let GU := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
  obtain ⟨hT,hU,hOld⟩ := LocalMaximalityCurveConformal.connection_transport (g0 := g0)
    mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh hh
  dsimp only
  refine ⟨hT,hU,?_⟩
  letI := GH
  letI := hT
  let V : (p : Space) → TangentSpace P p := ThinPartSourceSmooth.gradient Γh hh eh phi
  let q := fun p => Real.exp (2*phi p)
  let G : (p : Space) → TangentSpace P p := fun p => q p • V p
  rcases hOld with ⟨hV,hG,hGP,hMetric,hTor,hLC,hEq,hEval,hTrace,hLap⟩
  refine ⟨hV,hG,hGP,?_⟩
  letI := GU
  letI := hU
  let covU := ThinPartConnectionTransport.connection Space
  refine ⟨hMetric,hTor,hLC,hEq,hEval,hTrace,hLap,?_⟩
  have hphi := LocalMaximalityCurvePhi.phi_smooth (g0 := g0)
    mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γh prh eh eph)
  intro i k p hp v w
  exact LocalMaximalityChartHessian.gradient_symmetric (chart i k) (CurveAtlas.chart_mem i k)
    phi GU hU G hphi hGP p hp (hG.mdifferentiable (by simp) p) v w
end Bolza.LocalMaximalityCurveHessian
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityCurveHessian.Hessian_transport
  if i.type.hasSorry then Lean.throwError "recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "recovery in body"
