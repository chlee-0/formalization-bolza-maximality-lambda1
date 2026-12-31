/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceForms
public import Bolza.LocalMaximalityCurveGraph
public import Bolza.LocalMaximalityCurveDensityTransport
public import Bolza.LocalMaximalityCurveMetricAction
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveForms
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
include hc hr hbase hsmall


/-- The accepted all-vector nonlinear energy is the actual pulled mixed pairing. -/
theorem nonlinear_pairing (p : Space) :
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  ∀ v w : Plane,
    (LocalMaximalityModelMetric.bundle (gC := g0)).g.inner p
      (r p • LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall p v) w =
      FrameChange.assembledMetric cover rho p
        (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p v))
        (LocalMaximalityModelMetric.tangentEquiv p w) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  intro v w
  rw [← LocalMaximalitySourceForms.weighted_pairing
    (LocalMaximalityModelMetric.bundle (gC := gH)) (LocalMaximalityModelMetric.bundle (gC := g0))
    r (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall)
    (LocalMaximalityCurveMetricAction.action_pair mu hc cover phi hsmall rho hr hbase)]
  change r p * (gH).g.inner p
    (LocalMaximalityModelMetric.tangentEquiv p (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall p v))
    (LocalMaximalityModelMetric.tangentEquiv p (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall p w)) = _
  rw [LocalMaximalityCurveMetricAction.actionEquiv_apply,
    LocalMaximalityCurveMetricAction.actionEquiv_apply,
    ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]
  exact LocalMaximalityCurveMetric.weighted_energy mu hc cover rho hr hbase phi hsmall p _ _

include sm0 smh hg0 hgh ep0 eph

/-- On one actual baseline full-H1 graph, mixed mass, first moment and nonlinear energy
are exactly the weighted baseline integrals. All integrability is derived. -/
theorem forms_transport (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh) :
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
  let V := fun (u : H0) p => (letI := G0; ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u p)
  let N := fun (u v : H0) p => FrameChange.assembledMetric cover rho p
    (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p (V u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (V v p))
  ∃ E : H0 ≃L[ℝ] Hh,
    (∀ u,(E u).val =ᵐ[μH] u.val ∧ (E u).val =ᵐ[μ0] u.val) ∧
    (∀ u v, Integrable (fun p => r p*(u.val p*v.val p)) μ0 ∧
      LocalMaximalitySourceRayleigh.massForm Γh hh prh eh eph smh hGH Ah (E u) (E v) =
        ∫ p,r p*(u.val p*v.val p) ∂μ0) ∧
    (∀ u, Integrable (fun p => r p*u.val p) μ0 ∧
      (∫ p,(E u).val p ∂μH) = ∫ p,r p*u.val p ∂μ0) ∧
    (∀ u v, Integrable (N u v) μ0 ∧
      LocalMaximalitySourceRayleigh.energyForm Γh hh prh eh eph smh hGH Ah (E u) (E v) =
        ∫ p,N u v p ∂μ0) := by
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
  let V := fun (u : H0) p => (letI := G0; ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u p)
  let N := fun (u v : H0) p => FrameChange.assembledMetric cover rho p
    (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p (V u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (V v p))
  obtain ⟨E,hval,hgrad,hback⟩ := LocalMaximalityCurveGraph.graph_transport mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh Γ0 Γh h0 hh e0 eh ep0 eph A0 Ah
  have sp0 := sourceCover_surjective Γ0 pr0 e0 ep0
  have sph := sourceCover_surjective Γh prh eh eph
  have hm := areaRatio_measurable mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh sp0 sph
  have hv := source_volume_scale mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh Γ0 Γh h0 hh e0 eh ep0 eph
  have hp := LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall
  refine ⟨E,hval,?_,?_,?_⟩
  · intro u v
    exact LocalMaximalitySourceForms.mass_transport GH Γh hh prh eh eph smh hGH Ah μ0 r hm hp hv
      u.val v.val (E u) (E v) (hval u).1 (hval v).1
  · intro u
    exact LocalMaximalitySourceForms.mean_transport GH Γh hh prh eh eph smh hGH Ah μ0 r hm hp hv
      u.val (E u) (hval u).1
  · intro u v
    have H := LocalMaximalitySourceForms.energy_transport GH Γh hh prh eh eph smh hGH Ah sph
      G0 μ0 r hm hp hv (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall)
      (LocalMaximalityCurveMetricAction.action_pair mu hc cover phi hsmall rho hr hbase)
      (V u) (V v) (E u) (E v) (hgrad u) (hgrad v)
    have he : (fun p => G0.g.inner p
        (r p • LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall p (V u p)) (V v p)) = N u v := by
      funext p
      exact nonlinear_pairing mu hc cover rho hr hbase phi hsmall p (V u p) (V v p)
    rw [he] at H
    exact H
end Bolza.LocalMaximalityCurveForms
run_cmd do
  for n in [``Bolza.LocalMaximalityCurveForms.nonlinear_pairing,``Bolza.LocalMaximalityCurveForms.forms_transport] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    match i with
    | .thmInfo t => if t.value.hasSorry then Lean.throwError m!"{n}: recovery in proof"
    | _ => Lean.throwError "expected theorem"
