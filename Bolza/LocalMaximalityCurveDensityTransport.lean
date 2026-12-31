/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveDensityRegularity
public import Bolza.LocalMaximalitySourceDensityBounds
public import Bolza.LocalMaximalitySourceL2
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveDensityTransport
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set MeasureTheory Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- Each source volume installs its own literal pulled metric. -/
def sourceVolume (gC : RiemannianBundle (fun p : Space => TangentSpace C p))
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (e : Ambient Γ ≃ₜ Space) : Measure Space := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  exact ThinPartSourceVolume.metricVolume Γ h e

/-- Actual quotient-to-source agreement derives surjectivity. -/
theorem sourceCover_surjective (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (pr : ℍ → Space)
    (e : Ambient Γ ≃ₜ Space) (ep : ∀ z,e (ambientProjection Γ z)=pr z) :
    Function.Surjective pr := by
  intro p
  obtain ⟨z,hz⟩ := Quotient.mk_surjective (e.symm p)
  change ambientProjection Γ z=e.symm p at hz
  refine ⟨z,?_⟩
  rw [← ep z,hz,e.apply_symm_apply]

/-- Actual native/source volume agreement, with no measure correctness premise. -/
theorem sourceVolume_eq_native (gC : RiemannianBundle (fun p : Space => TangentSpace C p))
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → Space)
    (e : Ambient Γ ≃ₜ Space) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
    (sm : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace C z),gC.g.inner (pr z)
      (mfderiv C C pr z v) (mfderiv C C pr z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w)) :
    sourceVolume gC Γ h e=LocalMaximalityCurveModelVolume.realAtlasVolume gC := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gC)
  exact (LocalMaximalityModelSourceTrial.native_volume (gC := gC) Γ h pr e ep sm
    (LocalMaximalityCurveDensityRegularity.cover_isometry gC pr sm hg)).symm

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
include hc hr hbase hsmall sm0 smh hg0 hgh in
/-- Measurability is derived from the actual two-cover C1 result. -/
theorem areaRatio_measurable (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh) :
    Measurable r := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  exact (LocalMaximalityCurveDensityRegularity.areaRatio_C1 mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh sp0 sph).continuous.measurable

include hc hr hbase hsmall sm0 smh hg0 hgh in
/-- Compactness gives mutual finite domination for these actual native volumes. -/
theorem native_domination (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh) :
    ∃ c d : ℝ≥0∞,c≠(⊤ : ℝ≥0∞) ∧ d≠(⊤ : ℝ≥0∞) ∧ νH≤c • ν0 ∧ ν0≤d • νH := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : Nonempty Space := ⟨GluedCurve.infinity⟩
  have hrC := (LocalMaximalityCurveDensityRegularity.areaRatio_C1 mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh sp0 sph).continuous
  exact LocalMaximalitySourceDensityBounds.finite_domination ν0 νH r hrC
    (LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall)
    (LocalMaximalityCurveModelVolume.realAtlasVolume_scale mu hc cover rho hr hbase phi hsmall
      (areaRatio_measurable mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh sp0 sph))

variable (Γ0 Γh : Subgroup (ℍ ≃ᵢ ℍ)) (h0 : LocalDisjoint Γ0) (hh : LocalDisjoint Γh)
  (e0 : Ambient Γ0 ≃ₜ Space) (eh : Ambient Γh ≃ₜ Space)
  (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z)
local notation "μ0" => sourceVolume g0 Γ0 h0 e0
local notation "μH" => sourceVolume gH Γh hh eh
include hc hr hbase hsmall sm0 smh hg0 hgh ep0 eph

/-- Both actual source measures satisfy the constructed metric's density law. -/
theorem source_volume_scale : μH=(μ0).withDensity (fun p => ENNReal.ofReal (r p)) := by
  rw [sourceVolume_eq_native gH Γh hh prh eh eph smh hgh,
      sourceVolume_eq_native g0 Γ0 h0 pr0 e0 ep0 sm0 hg0]
  exact LocalMaximalityCurveModelVolume.realAtlasVolume_scale mu hc cover rho hr hbase phi hsmall
    (areaRatio_measurable mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh
      (sourceCover_surjective Γ0 pr0 e0 ep0) (sourceCover_surjective Γh prh eh eph))

/-- Domination is derived for the source measures used by the two source spaces. -/
theorem source_domination :
    ∃ c d : ℝ≥0∞,c≠(⊤ : ℝ≥0∞) ∧ d≠(⊤ : ℝ≥0∞) ∧ μH≤c • μ0 ∧ μ0≤d • μH := by
  rw [sourceVolume_eq_native gH Γh hh prh eh eph smh hgh,
      sourceVolume_eq_native g0 Γ0 h0 pr0 e0 ep0 sm0 hg0]
  exact native_domination mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh
    (sourceCover_surjective Γ0 pr0 e0 ep0) (sourceCover_surjective Γh prh eh eph)

/-- The same scalar values define an actual two-source L2 equivalence with both norm bounds.
This is memberwise scalar transport; it does not assert H1 graph admission. -/
theorem source_L2 :
    ∃ c d : ℝ≥0∞,c≠(⊤ : ℝ≥0∞) ∧ d≠(⊤ : ℝ≥0∞) ∧ μH≤c • μ0 ∧ μ0≤d • μH ∧
      ∃ E : Lp ℝ 2 μ0 ≃L[ℝ] Lp ℝ 2 μH,
        (∀ u,E u =ᵐ[μH] u ∧ E u =ᵐ[μ0] u) ∧
        ‖E.toContinuousLinearMap‖≤c.toReal^(1/2:ℝ) ∧
        ‖E.symm.toContinuousLinearMap‖≤d.toReal^(1/2:ℝ) := by
  obtain ⟨c,d,hcfin,hdfin,hf,hb⟩ := source_domination mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh Γ0 Γh h0 hh e0 eh ep0 eph
  exact ⟨c,d,hcfin,hdfin,hf,hb,LocalMaximalitySourceL2.equiv hcfin hdfin hf hb,
    fun u => ⟨LocalMaximalitySourceL2.equiv_ae hcfin hdfin hf hb u,
      LocalMaximalitySourceL2.equiv_ae_source hcfin hdfin hf hb u⟩,
    LocalMaximalitySourceL2.equiv_norm hcfin hdfin hf hb,
    LocalMaximalitySourceL2.equiv_symm_norm hcfin hdfin hf hb⟩
end Bolza.LocalMaximalityCurveDensityTransport

run_cmd do
  for name in [``Bolza.LocalMaximalityCurveDensityTransport.sourceVolume,
      ``Bolza.LocalMaximalityCurveDensityTransport.sourceCover_surjective,
      ``Bolza.LocalMaximalityCurveDensityTransport.sourceVolume_eq_native,
      ``Bolza.LocalMaximalityCurveDensityTransport.areaRatio_measurable,
      ``Bolza.LocalMaximalityCurveDensityTransport.native_domination,
      ``Bolza.LocalMaximalityCurveDensityTransport.source_volume_scale,
      ``Bolza.LocalMaximalityCurveDensityTransport.source_domination,
      ``Bolza.LocalMaximalityCurveDensityTransport.source_L2] do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry then Lean.throwError m!"{name}: recovery in type"
    match info with
    | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
    | .defnInfo defn => if defn.value.hasSorry then Lean.throwError m!"{name}: recovery in definition"
    | _ => Lean.throwError m!"{name}: unexpected declaration kind"
