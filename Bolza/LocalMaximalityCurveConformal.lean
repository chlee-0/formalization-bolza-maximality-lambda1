/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveUnscaledMetric
public import Bolza.LocalMaximalityConformalConnection
public import Bolza.ThinPartSourceSmooth
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveConformal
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
/-- Bind the literal target gradient, scaled gradient, constructed conformal LC connection
and dimension-two trace relation. The target scalar Laplacian is the existing one. -/
theorem connection_transport :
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
      -q p*ThinPartSourceSmooth.laplacian Γh hh eh phi p) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let GH := LocalMaximalityModelMetric.bundle (gC :=
    LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall)
  let GU := LocalMaximalityCurveUnscaledMetric.unscaled (g0 := g0) mu hc cover hsmall
  have sp0 := LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0
  have sph := LocalMaximalityCurveDensityTransport.sourceCover_surjective Γh prh eh eph
  have hphi := LocalMaximalityCurvePhi.phi_smooth (g0 := g0)
    mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh sp0 sph
  have hgH := LocalMaximalityCurveDensityRegularity.cover_isometry
    (LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall) prh smh hgh
  have hT : letI := GH;IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) := by
    letI := GH
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hgH sph
    exact IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤ω by simp)
  have hU : letI := GU;IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) := by
    letI := GU
    letI := LocalMaximalityCurveUnscaledMetric.unscaled_smooth (g0 := g0)
      mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh
    exact IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤∞ by simp)
  dsimp only
  refine ⟨hT,hU,?_⟩
  letI := GH
  letI := hT
  let V : (p : Space) → TangentSpace P p := ThinPartSourceSmooth.gradient Γh hh eh phi
  let q := fun p => Real.exp (2*phi p)
  let ell := mvfderiv P phi
  let G : (p : Space) → TangentSpace P p := fun p => q p • V p
  have hV : ContMDiff P (P).tangent 1 (fun p => (⟨p,V p⟩ : TangentBundle P Space)) :=
    (ThinPartSourceSmooth.gradientTest Γh hh prh eh eph smh phi hphi).regular
  have hq : ContMDiff P IR ∞ q :=
    Real.contDiff_exp.contMDiff.comp (contMDiff_const.mul hphi)
  have hG : ContMDiff P (P).tangent 1 (fun p => (⟨p,G p⟩ : TangentBundle P Space)) :=
    (hq.of_le (show (1 : ℕ∞ω)≤∞ by simp)).smul_section hV
  have hVP (p : Space) (U : TangentSpace P p) : GH.g.inner p (V p) U=ell p U := by
    exact ThinPartSourceSmooth.gradient_pair Γh hh prh eh eph smh hgH phi hphi p U
  have hqD (p : Space) := hq.mdifferentiable (by simp) p
  have hdq (p : Space) (X : TangentSpace P p) : mvfderiv P q p X=2*q p*ell p X :=
    LocalMaximalityConformalConnection.exp_derivative phi p (hphi.mdifferentiable (by simp) p) X
  have hp := LocalMaximalityCurveUnscaledMetric.target_pairing (g0 := g0) mu hc cover phi hsmall
  letI := GU
  letI := hU
  have hGP (p : Space) (U : TangentSpace P p) : GU.g.inner p (G p) U=ell p U := by
    calc
      _ = q p*GU.g.inner p (V p) U := by
        change inner ℝ (q p • V p) U=q p*inner ℝ (V p) U
        exact real_inner_smul_left _ _ _
      _ = GH.g.inner p (V p) U := (hp p (V p) U).symm
      _ = _ := hVP p U
  let covU := ThinPartConnectionTransport.connection Space
  let cov := LocalMaximalityConformalConnection.conformal ell G
  have hLC := LocalMaximalityConformalConnection.leviCivita ell G q hqD hdq hGP GH hT hp
  have hTrace := LocalMaximalityConformalConnection.trace_scaled ell G q hqD hdq hGP GH hT hp
  have hApply := LocalMaximalityConformalConnection.conformal_apply ell G
  refine ⟨hV,hG,hGP,?_⟩
  letI := GH
  letI := hT
  refine ⟨hLC.1.isMetricCompatible,hLC.1.torsion,hLC.1,hLC.2,?_,?_,?_⟩
  · intro Y p hY X
    exact (congrArg (fun L => L X) (hLC.2 Y p hY)).symm.trans (hApply Y p X)
  · intro p
    exact hTrace V p (hV.mdifferentiable (by simp) p)
  · intro p
    have ht := hTrace V p (hV.mdifferentiable (by simp) p)
    change LinearMap.trace ℝ (TangentSpace P p) (covU G p).toLinearMap=
      -q p*(-LinearMap.trace ℝ (TangentSpace P p) (ThinPartConnectionTransport.connection Space V p).toLinearMap)
    simpa only [neg_mul_neg] using ht
end Bolza.LocalMaximalityCurveConformal
run_cmd do
  let n := ``Bolza.LocalMaximalityCurveConformal.connection_transport
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
