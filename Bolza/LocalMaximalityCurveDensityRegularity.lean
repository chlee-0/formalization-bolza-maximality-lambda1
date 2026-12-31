/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveSourceTrial
public import Bolza.LocalMaximalitySourceDensityRegularity
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveDensityRegularity
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set Bundle
open scoped Manifold ContDiff UpperHalfPlane
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

variable (gC : RiemannianBundle (fun p : Space => TangentSpace C p))
  (pr : ℍ → Space)
  (sm : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω pr)
  (hg : ∀ (z : ℍ) (v w : TangentSpace C z),gC.g.inner (pr z)
    (mfderiv C C pr z v) (mfderiv C C pr z w) =
    upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
include sm hg in
theorem cover_isometry (z : ℍ) (v w : TangentSpace C z) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI := LocalMaximalityModelMetric.bundle (gC := gC)
    inner ℝ (mfderiv C P pr z v) (mfderiv C P pr z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  have hd : (LocalMaximalityModelMetric.tangentEquiv (pr z)).toContinuousLinearMap.comp
      (mfderiv C P pr z) = mfderiv C C pr z := by
    rw [LocalMaximalityModelMetric.tangentEquiv_coe]
    exact (mfderiv_comp z
      (ThinPartRealModel.identity_to_complex.mdifferentiableAt (by simp))
      (sm.mdifferentiable (by simp) z)).symm
  have hv (u : TangentSpace C z) : LocalMaximalityModelMetric.tangentEquiv (pr z)
      (mfderiv C P pr z u) = mfderiv C C pr z u := congrArg (fun L => L u) hd
  rw [LocalMaximalityModelMetric.inner_eq (gC := gC),hv,hv]
  exact hg z v w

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
include hc hr hbase hsmall sm0 smh hg0 hgh in
theorem areaRatio_C1 (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    ContMDiff P IR 1 (LocalMaximalityCurveVolume.areaRatio mu cover phi) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let gR0 := LocalMaximalityModelMetric.bundle (gC := g0)
  let gRh := LocalMaximalityModelMetric.bundle (gC := gH)
  have h0 := cover_isometry g0 pr0 sm0 hg0
  have hh := cover_isometry gH prh smh hgh
  apply LocalMaximalitySourceDensityRegularity.source_density_C1 gR0 gRh pr0 sm0 h0 prh smh hh sp0 sph
    (LocalMaximalityCurveVolume.areaRatio mu cover phi)
    (LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall)
  intro q v
  have h0p (a b : Fin 2) : gR0.g.inner q (v a) (v b)=g0.g.inner q
      (LocalMaximalityModelMetric.tangentEquiv q (v a)) (LocalMaximalityModelMetric.tangentEquiv q (v b)) :=
    LocalMaximalityModelMetric.inner_eq (gC := g0) q (v a) (v b)
  have hhp (a b : Fin 2) : gRh.g.inner q (v a) (v b)=(gH).g.inner q
      (LocalMaximalityModelMetric.tangentEquiv q (v a)) (LocalMaximalityModelMetric.tangentEquiv q (v b)) :=
    LocalMaximalityModelMetric.inner_eq (gC := gH) q (v a) (v b)
  rw [show (fun a b => gRh.g.inner q (v a) (v b)) = _ from funext (fun a => funext (hhp a)),
    show (fun a b => gR0.g.inner q (v a) (v b)) = _ from funext (fun a => funext (h0p a))]
  exact LocalMaximalityCurveVolume.tangent_gram_det (g0 := g0) mu hc cover rho hr hbase phi hsmall q
    (fun a => LocalMaximalityModelMetric.tangentEquiv q (v a))
end Bolza.LocalMaximalityCurveDensityRegularity

run_cmd do
  for name in [``Bolza.LocalMaximalityCurveDensityRegularity.cover_isometry,
      ``Bolza.LocalMaximalityCurveDensityRegularity.areaRatio_C1] do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry then
      let rec report (e : Lean.Expr) : Lean.Elab.Command.CommandElabM Unit := do
        match e with
        | .forallE binder domain body _ =>
          if domain.hasSorry then Lean.logInfo m!"recovery in binder {binder}: {repr domain}"
          report body
        | result => if result.hasSorry then Lean.logInfo m!"recovery in result: {repr result}"
      report info.type
      Lean.throwError m!"{name}: recovery in theorem type"
    match info with
    | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
    | _ => Lean.throwError m!"{name}: expected theorem"
