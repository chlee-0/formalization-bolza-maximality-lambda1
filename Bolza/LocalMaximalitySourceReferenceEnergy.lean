/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityModelSourceTrial
public import Bolza.LocalMaximalitySourceSmoothOperator
public import Bolza.LocalMaximalitySourceShifted
public import Bolza.LocalMaximalityCurveCoefficient
public import Bolza.LocalMaximalityCurveDensityTransport
public import Bolza.SmoothEnergy
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalitySourceReferenceEnergy
open Topology Set MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityCurveDensityTransport
local notation "C" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,Plane)
local notation "IR" => 𝓘(ℝ,ℝ)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  (cover : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=
    FrameChange.assembledMetric cover rho p v w)
  (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → Space)
  (e : Ambient Γ ≃ₜ Space) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
  (sm : letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω pr)
  (hg : letI := ThinPartRealModel.chartedSpace Space
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    ∀ (z : ℍ) (v w : TangentSpace C z),
      inner ℝ (mfderiv C P pr z v) (mfderiv C P pr z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v)
        (ThinPartFermiCovering.realTangent z w))
  (A : ThinPartAmbientL2.Cover Γ h)
include hr hbase

theorem reference_formula {Z : Type} [AddCommGroup Z] [Module ℝ Z]
    (T : Z →ₗ[ℝ] (Space → ℝ)) (hT : ∀ z,ContMDiff C IR ω (T z)) (z : Z) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    let sp := sourceCover_surjective Γ pr e ep
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg sp
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    let H := ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
    letI : NormedAddCommGroup H := ThinPartSourceH1.scalarNormedGroup Γ h pr e ep sm hg A
    letI : NormedSpace ℝ H := ThinPartSourceH1.scalarNormedSpace Γ h pr e ep sm hg A
    letI : InnerProductSpace ℝ H := ThinPartSourceH1.scalarInnerProduct Γ h pr e ep sm hg A
    letI : CompleteSpace H := ThinPartSourceH1.scalar_complete Γ h pr e ep sm hg A
    ∀ u : ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A,
      (∀ᵐ p ∂ThinPartSourceVolume.metricVolume Γ h e,u.val p=T z p) →
      LocalMaximalitySourceRayleigh.energyForm Γ h pr e ep sm hg A u u=
        ∫ p,4*‖SmoothFrame.coefficient T hT cover rho z p‖^2
          ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0 ∧
      LocalMaximalitySourceRayleigh.massForm Γ h pr e ep sm hg A u u=
        ∫ p,(T z p)^2 ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0 ∧
      (LocalMaximalitySourceShifted.reference Γ h pr e ep sm hg A).form u u=
        (∫ p,4*‖SmoothFrame.coefficient T hT cover rho z p‖^2
          ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0)+
        2*(∫ p,(T z p)^2 ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  let sp := sourceCover_surjective Γ pr e ep
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hg sp
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let H := ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A
  letI : NormedAddCommGroup H := ThinPartSourceH1.scalarNormedGroup Γ h pr e ep sm hg A
  letI : NormedSpace ℝ H := ThinPartSourceH1.scalarNormedSpace Γ h pr e ep sm hg A
  letI : InnerProductSpace ℝ H := ThinPartSourceH1.scalarInnerProduct Γ h pr e ep sm hg A
  letI : CompleteSpace H := ThinPartSourceH1.scalar_complete Γ h pr e ep sm hg A
  change ∀ u : ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hg A,
    (∀ᵐ p ∂ThinPartSourceVolume.metricVolume Γ h e,u.val p=T z p) →
    LocalMaximalitySourceRayleigh.energyForm Γ h pr e ep sm hg A u u=
      ∫ p,4*‖SmoothFrame.coefficient T hT cover rho z p‖^2
      ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0 ∧
    LocalMaximalitySourceRayleigh.massForm Γ h pr e ep sm hg A u u=
      ∫ p,(T z p)^2 ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0 ∧
    (LocalMaximalitySourceShifted.reference Γ h pr e ep sm hg A).form u u=
      (∫ p,4*‖SmoothFrame.coefficient T hT cover rho z p‖^2
      ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0)+
      2*(∫ p,(T z p)^2 ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0)
  intro u hu
  have hInf : ContMDiff C IR ∞ (T z) := (hT z).of_le (by simp)
  let target := LocalMaximalityModelSourceTrial.element (gC := g0)
    Γ h pr e ep sm hg A (T z) hInf
  have hLift : ThinPartSourceOperator.h1Lift Γ h pr e ep sm hg A target=u := by
    exact LocalMaximalitySourceSmoothOperator.lift_unique Γ h pr e ep sm hg A
      (T z) (ThinPartRealModel.scalar_smooth (T z) hInf) u hu
  let X0 := fun p => SmoothEnergy.gradient T cover rho z p
  have hpos := LocalMaximalityCurveCoefficient.rho_pos cover rho hr hbase
  have hX : ∀ p v,g0.g.inner p (X0 p) v=mfderiv C IR (T z) p v := by
    intro p v
    rw [hbase]
    exact SmoothEnergy.gradient_pairing T cover rho hr hpos z p v
  have hE : LocalMaximalitySourceRayleigh.energyForm Γ h pr e ep sm hg A u u=
      ∫ p,4*‖SmoothFrame.coefficient T hT cover rho z p‖^2
        ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0 := by
    rw [← hLift,LocalMaximalitySourceRayleigh.energy_apply,
      ThinPartSourceOperator.laplace_weak,ThinPartSourceOperator.h1Lift_value]
    change inner ℝ (ThinPartSourceOperator.laplace Γ h pr e ep sm hg A target)
      target.val=_
    rw [LocalMaximalityModelSourceTrial.energy_formula (gC := g0)
      Γ h pr e ep sm hg A (T z) hInf X0 hX]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall (fun p => by
      change g0.g.inner p (X0 p) (X0 p)=
        4*‖SmoothFrame.coefficient T hT cover rho z p‖^2
      rw [hbase]
      exact SmoothEnergy.energyDensity_eq T hT cover rho hr hpos z p)
  have hM : LocalMaximalitySourceRayleigh.massForm Γ h pr e ep sm hg A u u=
      ∫ p,(T z p)^2 ∂LocalMaximalityCurveModelVolume.realAtlasVolume g0 := by
    rw [LocalMaximalitySourceRayleigh.mass_diag,← hLift,
      ThinPartSourceOperator.h1Lift_value]
    exact LocalMaximalityModelSourceTrial.mass_formula (gC := g0)
      Γ h pr e ep sm hg A (T z) hInf
  exact ⟨hE,hM,by rw [LocalMaximalitySourceShifted.reference_apply,hE,hM]⟩
end Bolza.LocalMaximalitySourceReferenceEnergy

run_cmd do
  let n := ``Bolza.LocalMaximalitySourceReferenceEnergy.reference_formula
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
