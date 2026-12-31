/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurvePhiPhysical
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Bolza.LocalMaximalityNegativeLoad
public import Bolza.LocalMaximalityCurvePhiOperator
public import Bolza.LocalMaximalityCurveConformalCurvature
public import Bolza.LocalMaximalityCurveWeakPositive
public import Bolza.LocalMaximalityCurvePhiH1
public import Bolza.LocalMaximalitySourceSmoothOperator
public import Bolza.LocalMaximalityCurveShifted
public import Bolza.LocalMaximalitySourceNegativeH1
public import Bolza.LocalMaximalityCurveFullEnergy
public import Bolza.LocalMaximalitySourceShifted
public import Bolza.LocalMaximalityShiftedGraph
public import Bolza.LocalMaximalityCurveForms
public import Bolza.KernelLoads
public import Bolza.LocalMaximalityCurveCoercive
public import Bolza.LocalMaximalityCurveCoefficientEnergy
public import Bolza.HigherEnergy
public import Bolza.LocalMaximalityHigherGraphBounds
public import Bolza.LocalMaximalitySourceCoerciveTransport
public import Bolza.ReferenceResolvent
public import Bolza.LocalMaximalitySourceMeanZero
public import Bolza.LocalMaximalityCurveGraph
public import Bolza.LocalMaximalityCurveDensityTransport
public import Bolza.LocalMaximalityCurveMetricAction
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurvePhiRange
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set MeasureTheory Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityCurveDensityTransport
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Derive full support of the literal actual source volume from its supplied cover. -/
theorem source_fullSupport (gC : RiemannianBundle (fun p : Space => TangentSpace C p))
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → Space)
    (e : Ambient Γ ≃ₜ Space) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
    (sm : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace C z),gC.g.inner (pr z)
      (mfderiv C C pr z v) (mfderiv C C pr z w)=
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w)) :
    (sourceVolume gC Γ h e).IsOpenPosMeasure := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  change (ThinPartSourceVolume.metricVolume Γ h e).IsOpenPosMeasure
  constructor
  intro U hU hne
  exact ne_of_gt (ThinPartSourceVolume.metricVolume_open_positive Γ h pr e ep sm
    (LocalMaximalityCurveDensityRegularity.cover_isometry gC pr sm hg) U hU hne)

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


/-- Pointwise intrinsic lower bounds from one prior SAME-F/Q AE consumer and DERIVED actual full support. -/
theorem pointwise_lower
    (hhol : ∀ (i : Bool) (k : Kind),DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target)
    (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh)
    (k : ℝ) (hk : 0≤k) (hk1 : k<1)
    (cs : ℝ) (hcs : 0<cs)
    (hmu : AEStronglyMeasurable (BeltramiEnergy.selected cover mu) μ0)
    (hm : ∀ᵐ p ∂μ0,‖BeltramiEnergy.selected cover mu p‖≤k) :
    (sourceVolume g0 Γ0 h0 e0).IsOpenPosMeasure ∧
    (sourceVolume gH Γh hh eh).IsOpenPosMeasure ∧
    ∀ p,0≤phi p ∧ 1≤Real.exp (2*phi p) ∧
      1-‖BeltramiEnergy.selected cover mu p‖^2≤r p := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  let G0 := LocalMaximalityModelMetric.bundle (gC := g0)
  let GH := LocalMaximalityModelMetric.bundle (gC := gH)
  let hG0 := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0
  let hGH := LocalMaximalityCurveDensityRegularity.cover_isometry gH prh smh hgh
  let sp0 := sourceCover_surjective Γ0 pr0 e0 ep0
  let sph := sourceCover_surjective Γh prh eh eph
  letI := G0
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hG0 sp0
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let H0 := ThinPartSourceH1.ScalarH1 Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : NormedAddCommGroup H0 := ThinPartSourceH1.scalarNormedGroup Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : NormedSpace ℝ H0 := ThinPartSourceH1.scalarNormedSpace Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : InnerProductSpace ℝ H0 := ThinPartSourceH1.scalarInnerProduct Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : CompleteSpace H0 := ThinPartSourceH1.scalar_complete Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let F0 := LocalMaximalitySourceShifted.reference Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let D0 := LocalMaximalitySourceRayleigh.energyForm Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let M0 := LocalMaximalitySourceRayleigh.massForm Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let lf := LocalMaximalitySourceShifted.load Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let V := fun (u : H0) p => ThinPartSourceH1.gradient Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u p
  letI := GH
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh hGH sph
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let Hh := ThinPartSourceH1.ScalarH1 Γh hh prh eh eph smh hGH Ah
  letI : NormedAddCommGroup Hh := ThinPartSourceH1.scalarNormedGroup Γh hh prh eh eph smh hGH Ah
  letI : NormedSpace ℝ Hh := ThinPartSourceH1.scalarNormedSpace Γh hh prh eh eph smh hGH Ah
  let Dh := LocalMaximalitySourceRayleigh.energyForm Γh hh prh eh eph smh hGH Ah
  let K := fun (u v : H0) p => FrameChange.assembledMetric cover rho p
    (InverseMetric.actual mu cover p (LocalMaximalityModelMetric.tangentEquiv p (V u p)))
    (LocalMaximalityModelMetric.tangentEquiv p (V v p))
  obtain ⟨hm2,D,hD,hAE,he,hbaseD,values,hv,hvalues,F,Q,hval,hK,hw,hQc,hrelative,hs,
      hweak,hsol,hres,hpair,hnegative,hpositive,p0,t,hp0,ht,hLift,hL,hweakphi,hbaseline,
      hLphysical,hweakphysical,hbaselinephysical,hPhi,hq,hDensity⟩ :=
    LocalMaximalityCurvePhiPhysical.nonnegative_transport (g0 := g0)
      mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh
      Γ0 Γh h0 hh e0 eh ep0 eph hhol A0 Ah k hk hk1 cs hcs hmu hm
  have hs0 := source_fullSupport g0 Γ0 h0 pr0 e0 ep0 sm0 hg0
  have hsh := source_fullSupport gH Γh hh prh eh eph smh hgh
  letI := hs0
  have hphi := LocalMaximalityCurvePhi.phi_smooth (g0 := g0)
    mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh sp0 sph
  have hmin : (fun p => min (phi p) 0)=ᵐ[μ0] (0 : Space → ℝ) :=
    hPhi.mono fun p hp => min_eq_right hp
  have heq : (fun p => min (phi p) 0)=(0 : Space → ℝ) :=
    ((hphi.continuous.min continuous_const).ae_eq_iff_eq μ0 continuous_const).mp hmin
  refine ⟨hs0,hsh,?_⟩
  intro p
  have hp : 0≤phi p := by
    have he := congrFun heq p
    have hle := min_le_left (phi p) (0 : ℝ)
    rw [he] at hle
    exact hle
  have hqp : 1≤Real.exp (2*phi p) := Real.one_le_exp (by linarith)
  refine ⟨hp,hqp,?_⟩
  have hd := InverseMetric.denominator_pos _ (hsmall p)
  change 1-‖BeltramiEnergy.selected cover mu p‖^2≤
    Real.exp (2*phi p)*(1-‖BeltramiEnergy.selected cover mu p‖^2)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hqp hd.le
end Bolza.LocalMaximalityCurvePhiRange
run_cmd do
  for n in [``Bolza.LocalMaximalityCurvePhiRange.source_fullSupport,
      ``Bolza.LocalMaximalityCurvePhiRange.pointwise_lower] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
