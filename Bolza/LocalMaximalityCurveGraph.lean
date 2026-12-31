/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceGraph
public import Bolza.LocalMaximalityCurveDensityTransport
public import Bolza.LocalMaximalityCurveMetricAction
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveGraph
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set MeasureTheory Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityCurveDensityTransport
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  [IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace C p)]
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
local notation "r" => LocalMaximalityCurveVolume.areaRatio mu cover phi
local notation "ν0" => LocalMaximalityCurveModelVolume.realAtlasVolume g0
local notation "νH" => LocalMaximalityCurveModelVolume.realAtlasVolume gH
variable (Γ0 Γh : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : LocalDisjoint Γ0) (hh : LocalDisjoint Γh)
  (e0 : Ambient Γ0 ≃ₜ Space) (eh : Ambient Γh ≃ₜ Space)
  (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z)
local notation "μ0" => sourceVolume g0 Γ0 h0 e0
local notation "μH" => sourceVolume gH Γh hh eh
include hc hr hbase hsmall sm0 smh hg0 hgh ep0 eph


/-- Actual constructed-curve H1 graphs have one same-value continuous linear equivalence.
Both selected gradients use the literal actual J and its inverse in their own source volumes. -/
theorem graph_transport (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh) :
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let G0 := LocalMaximalityModelMetric.bundle (gC := g0)
  let GH := LocalMaximalityModelMetric.bundle (gC := gH)
  let hG0 := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0
  let hGH := LocalMaximalityCurveDensityRegularity.cover_isometry gH prh smh hgh
  letI := G0
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI := GH
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hGH Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hGH Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hGH Ah
  ∃ E : H0 ≃L[ℝ] Hh,
    (∀ u, (E u).val =ᵐ[μH] u.val ∧ (E u).val =ᵐ[μ0] u.val) ∧
    (∀ u, ∀ᵐ p ∂μH,
      ThinPartSourceH1.gradient Γh hh prh eh eph smh hGH Ah (E u) p =
        LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall p
          (letI := G0; ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u p)) ∧
    (∀ w, ∀ᵐ p ∂μ0,
      (letI := G0; ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 (E.symm w) p) =
        (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall p).symm
          (ThinPartSourceH1.gradient Γh hh prh eh eph smh hGH Ah w p)) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let G0 := LocalMaximalityModelMetric.bundle (gC := g0)
  let GH := LocalMaximalityModelMetric.bundle (gC := gH)
  let hG0 := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0
  let hGH := LocalMaximalityCurveDensityRegularity.cover_isometry gH prh smh hgh
  letI := G0
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI := GH
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hGH Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hGH Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hGH Ah
  have sp0 := sourceCover_surjective Γ0 pr0 e0 ep0
  have sph := sourceCover_surjective Γh prh eh eph
  have hrc := LocalMaximalityCurveDensityRegularity.areaRatio_C1 mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh sp0 sph
  have hv := source_volume_scale mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh Γ0 Γh h0 hh e0 eh ep0 eph
  obtain ⟨c,d,hcf,hdf,hf,hb⟩ := source_domination mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh Γ0 Γh h0 hh e0 eh ep0 eph
  let E : H0 ≃L[ℝ] Hh := LocalMaximalitySourceGraph.graphEquiv G0 GH Γ0 h0 pr0 e0 ep0 sm0 hG0
    Γh hh prh eh eph smh hGH sp0 sph r hrc
    (LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall) hv hcf hdf hf hb
    (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall)
    (LocalMaximalityCurveMetricAction.action_pair mu hc cover phi hsmall rho hr hbase) A0 Ah
  refine ⟨E,?_,?_,?_⟩
  · intro u
    have hval := LocalMaximalitySourceGraph.graphEquiv_value G0 GH Γ0 h0 pr0 e0 ep0 sm0 hG0
      Γh hh prh eh eph smh hGH sp0 sph r hrc
      (LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall) hv hcf hdf hf hb
      (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall)
      (LocalMaximalityCurveMetricAction.action_pair mu hc cover phi hsmall rho hr hbase) A0 Ah u
    change (E u).val = _ at hval
    rw [hval]
    exact ⟨LocalMaximalitySourceL2.equiv_ae hcf hdf hf hb u.val,
      LocalMaximalitySourceL2.equiv_ae_source hcf hdf hf hb u.val⟩
  · intro u
    exact LocalMaximalitySourceGraph.gradient_forward G0 GH Γ0 h0 pr0 e0 ep0 sm0 hG0
      Γh hh prh eh eph smh hGH sp0 sph r hrc
      (LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall) hv hcf hdf hf hb
      (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall)
      (LocalMaximalityCurveMetricAction.action_pair mu hc cover phi hsmall rho hr hbase) A0 Ah
      u.val (E u).val u.property (E u).property
      (LocalMaximalitySourceGraph.graphEquiv_value G0 GH Γ0 h0 pr0 e0 ep0 sm0 hG0
        Γh hh prh eh eph smh hGH sp0 sph r hrc
        (LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall) hv hcf hdf hf hb
        (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall)
        (LocalMaximalityCurveMetricAction.action_pair mu hc cover phi hsmall rho hr hbase) A0 Ah u)
  · intro w
    exact LocalMaximalitySourceGraph.gradient_backward G0 GH Γ0 h0 pr0 e0 ep0 sm0 hG0
      Γh hh prh eh eph smh hGH sp0 sph r hrc
      (LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall) hv hcf hdf hf hb
      (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall)
      (LocalMaximalityCurveMetricAction.action_pair mu hc cover phi hsmall rho hr hbase) A0 Ah
      w.val (E.symm w).val w.property (E.symm w).property
      (LocalMaximalitySourceGraph.graphEquiv_symm_value G0 GH Γ0 h0 pr0 e0 ep0 sm0 hG0
        Γh hh prh eh eph smh hGH sp0 sph r hrc
        (LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall) hv hcf hdf hf hb
        (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall)
        (LocalMaximalityCurveMetricAction.action_pair mu hc cover phi hsmall rho hr hbase) A0 Ah w)
end Bolza.LocalMaximalityCurveGraph
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityCurveGraph.graph_transport
  if i.type.hasSorry then Lean.throwError "graph_transport: recovery in type"
  match i with
  | .thmInfo t => if t.value.hasSorry then Lean.throwError "graph_transport: recovery in proof"
  | _ => Lean.throwError "expected theorem"
