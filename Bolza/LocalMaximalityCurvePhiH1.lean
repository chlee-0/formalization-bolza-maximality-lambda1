/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurvePhi
public import Bolza.LocalMaximalitySourceSmoothH1
public import Bolza.LocalMaximalityCurveDensityTransport
public import Bolza.LocalMaximalitySourceSmoothDensity
public import Bolza.LocalMaximalityConformalAlgebra
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurvePhiH1
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set Bundle MeasureTheory Filter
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


variable (Γ0 : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : LocalDisjoint Γ0)
  (e0 : Ambient Γ0 ≃ₜ Space) (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)
  (A0 : ThinPartAmbientL2.Cover Γ0 h0)
  (Γh : Subgroup (ℍ ≃ᵢ ℍ)) (eh : Ambient Γh ≃ₜ Space)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z)
include hc hr hbase sm0 smh hg0 hgh ep0 eph in
/-- Both actual metrics force smoothness and admit the literal phi in the existing baseline full H1.
Cover surjectivity, metric regularity and H1 correctness are derived from geometry. -/
theorem phi_admission :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    let hG := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hG
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    ∃ u : ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hG A0,
      ∀ᵐ p ∂LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ0 h0 e0,
        ThinPartSourceH1.value Γ0 h0 pr0 e0 ep0 sm0 hG A0 u p=phi p := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  let hG := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hG
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  have hs := LocalMaximalityCurvePhi.phi_smooth (g0 := g0) mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γh prh eh eph)
  exact LocalMaximalitySourceSmoothH1.smooth_admission Γ0 h0 pr0 e0 ep0 sm0 hG A0 phi hs
end Bolza.LocalMaximalityCurvePhiH1
run_cmd do
  let name := ``Bolza.LocalMaximalityCurvePhiH1.phi_admission
  let info ← Lean.getConstInfo name
  if info.type.hasSorry then Lean.throwError m!"{name}: recovery in theorem type"
  match info with
  | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
  | _ => Lean.throwError m!"{name}: expected theorem"
