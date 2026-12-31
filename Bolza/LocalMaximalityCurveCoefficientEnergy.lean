/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveH1Coefficient
public import Bolza.LocalMaximalitySourceCoercive
public import Bolza.HigherEnergy
public import Bolza.LocalMaximalityModelTangent
public import Bolza.LocalMaximalityCurveDensityTransport
public import Bolza.LocalMaximalitySourceGradientLinearity
public import Bolza.LocalMaximalitySourceMeanZero
public import Bolza.LocalMaximalityL2Representative
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveCoefficientEnergy
open Topology Set Filter MeasureTheory Bundle
open scoped ContDiff Manifold UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityCurveCoefficient LocalMaximalityCurveCoefficientAdmission
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable (cover : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)


variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  [IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace C p)]
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)

variable (pr : ℍ → Space)
  (sm : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω pr)
  (hg : ∀ (z : ℍ) (v w : TangentSpace C z),g0.g.inner (pr z)
    (mfderiv C C pr z v) (mfderiv C C pr z w)=
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (e : Ambient Γ ≃ₜ Space)
  (ep : ∀ z,e (ambientProjection Γ z)=pr z) (A : ThinPartAmbientL2.Cover Γ h)
include hr hbase sm hg ep in
/-- One baseline coefficient section identifies the actual reference form on the actual graph norm. -/
theorem energy_admission :
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  let hG := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr sm hg
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hG
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let H := ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hG A
  letI : NormedAddCommGroup H := ThinPartSourceH1.scalarNormedGroup Γ h pr e ep sm hG A
  letI : NormedSpace ℝ H := ThinPartSourceH1.scalarNormedSpace Γ h pr e ep sm hG A
  letI : InnerProductSpace ℝ H := ThinPartSourceH1.scalarInnerProduct Γ h pr e ep sm hG A
  let W := LocalMaximalitySourceMeanZero.meanZero Γ h pr e ep sm hG A
  letI : CompleteSpace W := LocalMaximalitySourceMeanZero.meanZero_complete Γ h pr e ep sm hG A
  let F0 := LocalMaximalitySourceCoercive.reference Γ h pr e ep sm hG A
  let vol := LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ h e
  let G := ThinPartSourceH1.gradient Γ h pr e ep sm hG A
  ∃ D : W →ₗ[ℝ] (Space → ℂ), ∃ hD : ∀ u,MemLp (D u) 2 vol,
    (∀ u,D u =ᵐ[vol] LocalMaximalityCurveH1Coefficient.raw cover rho (G u.val)) ∧
    (∀ u,GradientForm.energy vol (D u)=F0.form u u) ∧
    (∀ u v,NonlinearForm.integralForm vol D hD u v=F0.form u v) ∧
    (∀ u,GradientForm.energy vol (D u)≤‖u‖^2) ∧
    (∀ u v,|NonlinearForm.integralForm vol D hD u v|≤‖u‖*‖v‖) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  let hG := LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr sm hg
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm hG
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ pr e ep)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
  let H := ThinPartSourceH1.ScalarH1 Γ h pr e ep sm hG A
  letI : NormedAddCommGroup H := ThinPartSourceH1.scalarNormedGroup Γ h pr e ep sm hG A
  letI : NormedSpace ℝ H := ThinPartSourceH1.scalarNormedSpace Γ h pr e ep sm hG A
  letI : InnerProductSpace ℝ H := ThinPartSourceH1.scalarInnerProduct Γ h pr e ep sm hG A
  let W := LocalMaximalitySourceMeanZero.meanZero Γ h pr e ep sm hG A
  letI : CompleteSpace W := LocalMaximalitySourceMeanZero.meanZero_complete Γ h pr e ep sm hG A
  let F0 := LocalMaximalitySourceCoercive.reference Γ h pr e ep sm hG A
  let vol := LocalMaximalityCurveDensityTransport.sourceVolume g0 Γ h e
  let G := ThinPartSourceH1.gradient Γ h pr e ep sm hG A
  obtain ⟨d,D,hD,hd,hAE⟩ := LocalMaximalityCurveH1Coefficient.mean_zero_admission
    cover rho hr hbase pr sm hg Γ h e ep A
  have hsq (u : W) : GradientForm.energy vol (D u)=
      ∫ p,@norm (TangentSpace P p) _ (G u.val p)^2 ∂vol := by
    rw [GradientForm.energy,← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hAE u] with p hp
    rw [hp]
    exact LocalMaximalityCurveH1Coefficient.raw_norm cover rho hr hbase (G u.val) p
  have he (u : W) : GradientForm.energy vol (D u)=F0.form u u := by
    rw [LocalMaximalitySourceCoercive.reference_apply,LocalMaximalitySourceRayleigh.energy_apply]
    rw [hsq]
    change (∫ p,@norm (TangentSpace P p) _ (G u.val p)^2 ∂vol)=
      ∫ p,@inner ℝ (TangentSpace P p) _ (G u.val p) (G u.val p) ∂vol
    simp only [real_inner_self_eq_norm_sq]
  have hs (u v : W) : F0.form u v=F0.form v u := by
    rw [LocalMaximalitySourceCoercive.reference_apply,LocalMaximalitySourceCoercive.reference_apply]
    exact LocalMaximalitySourceRayleigh.energy_symmetric Γ h pr e ep sm hG A _ _
  have hm (u v : W) : NonlinearForm.integralForm vol D hD u v=F0.form u v := by
    have hx := he (u+v)
    rw [← NonlinearForm.integralForm_diag vol D hD] at hx
    simp only [map_add,LinearMap.add_apply,IsAddApply.add_apply] at hx
    rw [NonlinearForm.integralForm_symm vol D hD v u,hs v u] at hx
    have hu := he u
    have hv := he v
    rw [← NonlinearForm.integralForm_diag vol D hD] at hu hv
    linarith
  have hb (u : W) : GradientForm.energy vol (D u)≤‖u‖^2 := by
    have hn := ThinPartSourceH1.scalar_norm_energy Γ h pr e ep sm hG A u.val
    change ‖(u : H)‖^2=‖ThinPartSourceH1.value Γ h pr e ep sm hG A u.val‖^2+
      ∫ p,@norm (TangentSpace P p) _ (G u.val p)^2 ∂vol at hn
    rw [hsq]
    change (∫ p,@norm (TangentSpace P p) _ (G u.val p)^2 ∂vol)≤‖(u : H)‖^2
    nlinarith [sq_nonneg ‖ThinPartSourceH1.value Γ h pr e ep sm hG A u.val‖]
  refine ⟨D,hD,hAE,he,hm,hb,?_⟩
  intro u v
  simpa only [one_mul] using NonlinearForm.integralForm_bound vol D hD 1 zero_le_one
    (fun w => by simpa only [one_mul] using hb w) u v
end Bolza.LocalMaximalityCurveCoefficientEnergy
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityCurveCoefficientEnergy.energy_admission
  if i.type.hasSorry then Lean.throwError "energy_admission: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError "energy_admission: recovery in body"
