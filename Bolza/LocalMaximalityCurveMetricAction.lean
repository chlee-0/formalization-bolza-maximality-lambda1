/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalitySourceMetricAction
public import Bolza.LocalMaximalityCurveDensityRegularity
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveMetricAction
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Bundle
open scoped Manifold ContDiff UpperHalfPlane
open GluedCurve CurveAtlas ThinPartFermi
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover) (phi : Space → ℝ)
  (hsmall : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1)
local notation "r" => LocalMaximalityCurveVolume.areaRatio mu cover phi

/-- The literal inverse-metric gradient and its inverse, with the actual area density. -/
def complexEquiv (p : Space) : TangentSpace C p ≃ₗ[ℝ] TangentSpace C p := by
  have hrpos : 0 < r p := by
    dsimp only [LocalMaximalityCurveVolume.areaRatio,LocalMaximalityCurveMetric.weight]
    exact mul_pos (Real.exp_pos _) (InverseMetric.denominator_pos _ (hsmall p))
  refine { toLinearMap := (r p)⁻¹ • InverseMetric.actual mu cover p
           invFun := fun v => r p • InverseMetric.actualInverse mu cover p v
           left_inv := ?_
           right_inv := ?_ }
  · intro v
    simp only [LinearMap.toFun_eq_coe,LinearMap.smul_apply,map_smul,smul_smul]
    rw [InverseMetric.actual_inverse_left mu hc cover p (hsmall p),
      mul_inv_cancel₀ hrpos.ne',one_smul]
  · intro v
    simp only [LinearMap.toFun_eq_coe,LinearMap.smul_apply,map_smul,smul_smul]
    rw [InverseMetric.actual_inverse mu hc cover p (hsmall p),
      mul_inv_cancel₀ hrpos.ne',one_smul]

theorem complexEquiv_apply (p : Space) (v : TangentSpace C p) :
    complexEquiv mu hc cover phi hsmall p v = LocalMaximalityCurveMetric.gradient mu cover phi p v := rfl

theorem complexEquiv_symm_apply (p : Space) (v : TangentSpace C p) :
    (complexEquiv mu hc cover phi hsmall p).symm v = r p • InverseMetric.actualInverse mu cover p v := rfl

/-- The actual identity-model derivative conjugates both literal complex actions. -/
def actionEquiv (p : Space) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    Plane ≃ₗ[ℝ] Plane := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  exact (LocalMaximalityModelMetric.tangentEquiv p).toLinearEquiv.trans
    ((complexEquiv mu hc cover phi hsmall p).trans
      (LocalMaximalityModelMetric.tangentEquiv p).symm.toLinearEquiv)

theorem actionEquiv_apply (p : Space) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    ∀ v : Plane,actionEquiv mu hc cover phi hsmall p v =
      (LocalMaximalityModelMetric.tangentEquiv p).symm
        (LocalMaximalityCurveMetric.gradient mu cover phi p (LocalMaximalityModelMetric.tangentEquiv p v)) := by
  intro v
  rfl

theorem actionEquiv_symm_apply (p : Space) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    ∀ v : Plane,(actionEquiv mu hc cover phi hsmall p).symm v =
      r p • (LocalMaximalityModelMetric.tangentEquiv p).symm
        (InverseMetric.actualInverse mu cover p (LocalMaximalityModelMetric.tangentEquiv p v)) := by
  intro v
  change (LocalMaximalityModelMetric.tangentEquiv p).symm
    (r p • InverseMetric.actualInverse mu cover p (LocalMaximalityModelMetric.tangentEquiv p v)) = _
  exact map_smul _ _ _

variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
local notation "gH" => LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall
include hr hbase in
/-- Pairing follows from the constructed metric and authenticated inverse coefficient. -/
theorem action_pair (p : Space) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    ∀ v w : Plane,
      (LocalMaximalityModelMetric.bundle (gC := gH)).g.inner p
        (actionEquiv mu hc cover phi hsmall p v) w =
      (LocalMaximalityModelMetric.bundle (gC := g0)).g.inner p v w := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  intro v w
  rw [actionEquiv_apply]
  change (gH).g.inner p
    (LocalMaximalityModelMetric.tangentEquiv p ((LocalMaximalityModelMetric.tangentEquiv p).symm
      (LocalMaximalityCurveMetric.gradient mu cover phi p (LocalMaximalityModelMetric.tangentEquiv p v))))
    (LocalMaximalityModelMetric.tangentEquiv p w) = _
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact LocalMaximalityCurveMetric.gradient_pair (g0 := g0) mu hc cover rho hr hbase phi hsmall p _ _

variable (pr0 prh : ℍ → Space)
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
include hr hbase sm0 smh hg0 hgh in
/-- The literal constructed action is continuous on the actual real total tangent bundle. -/
theorem action_continuous (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    Continuous (fun u : TangentBundle P Space =>
      (⟨u.proj,actionEquiv mu hc cover phi hsmall u.proj u.2⟩ : TangentBundle P Space)) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  exact LocalMaximalitySourceMetricAction.source_action_continuous
    (LocalMaximalityModelMetric.bundle (gC := g0)) (LocalMaximalityModelMetric.bundle (gC := gH))
    pr0 sm0 (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)
    prh smh (LocalMaximalityCurveDensityRegularity.cover_isometry gH prh smh hgh) sp0 sph
    (fun p => (actionEquiv mu hc cover phi hsmall p).toLinearMap)
    (action_pair mu hc cover phi hsmall rho hr hbase)

include hr hbase sm0 smh hg0 hgh in
/-- The literal inverse has the same total-bundle continuity. -/
theorem inverse_continuous (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    Continuous (fun u : TangentBundle P Space =>
      (⟨u.proj,(actionEquiv mu hc cover phi hsmall u.proj).symm u.2⟩ : TangentBundle P Space)) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  exact LocalMaximalitySourceMetricAction.source_inverse_continuous
    (LocalMaximalityModelMetric.bundle (gC := g0)) (LocalMaximalityModelMetric.bundle (gC := gH))
    pr0 sm0 (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)
    prh smh (LocalMaximalityCurveDensityRegularity.cover_isometry gH prh smh hgh) sp0 sph
    (actionEquiv mu hc cover phi hsmall) (action_pair mu hc cover phi hsmall rho hr hbase)

include hr hbase sm0 smh hg0 hgh in
theorem action_borel (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (V : Space → Plane)
    (hV : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
      @Measurable Space (TangentBundle P Space) inferInstance (borel _)
        (fun p => (⟨p,V p⟩ : TangentBundle P Space))) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    @Measurable Space (TangentBundle P Space) inferInstance (borel _)
      (fun p => (⟨p,actionEquiv mu hc cover phi hsmall p (V p)⟩ : TangentBundle P Space)) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  exact (action_continuous mu hc cover phi hsmall rho hr hbase pr0 prh sm0 smh hg0 hgh sp0 sph).borel_measurable.comp hV

include hr hbase sm0 smh hg0 hgh in
theorem inverse_borel (sp0 : Function.Surjective pr0) (sph : Function.Surjective prh)
    (V : Space → Plane)
    (hV : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
      @Measurable Space (TangentBundle P Space) inferInstance (borel _)
        (fun p => (⟨p,V p⟩ : TangentBundle P Space))) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    @Measurable Space (TangentBundle P Space) inferInstance (borel _)
      (fun p => (⟨p,(actionEquiv mu hc cover phi hsmall p).symm (V p)⟩ : TangentBundle P Space)) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  exact (inverse_continuous mu hc cover phi hsmall rho hr hbase pr0 prh sm0 smh hg0 hgh sp0 sph).borel_measurable.comp hV
end Bolza.LocalMaximalityCurveMetricAction

run_cmd do
  for name in [``Bolza.LocalMaximalityCurveMetricAction.complexEquiv,
      ``Bolza.LocalMaximalityCurveMetricAction.complexEquiv_apply,
      ``Bolza.LocalMaximalityCurveMetricAction.complexEquiv_symm_apply,
      ``Bolza.LocalMaximalityCurveMetricAction.actionEquiv,
      ``Bolza.LocalMaximalityCurveMetricAction.actionEquiv_apply,
      ``Bolza.LocalMaximalityCurveMetricAction.actionEquiv_symm_apply,
      ``Bolza.LocalMaximalityCurveMetricAction.action_pair,
      ``Bolza.LocalMaximalityCurveMetricAction.action_continuous,
      ``Bolza.LocalMaximalityCurveMetricAction.inverse_continuous,
      ``Bolza.LocalMaximalityCurveMetricAction.action_borel,
      ``Bolza.LocalMaximalityCurveMetricAction.inverse_borel] do
    let info ← Lean.getConstInfo name
    if info.type.hasSorry then
      let rec report (e : Lean.Expr) : Lean.Elab.Command.CommandElabM Unit := do
        match e with
        | .forallE binder domain body _ =>
          if domain.hasSorry then Lean.logInfo m!"recovery in binder {binder}: {repr domain}"
          report body
        | result => if result.hasSorry then Lean.logInfo m!"recovery in result: {repr result}"
      report info.type
      Lean.throwError m!"{name}: recovery in type"
    match info with
    | .thmInfo thm => if thm.value.hasSorry then Lean.throwError m!"{name}: recovery in proof"
    | .defnInfo defn => if defn.value.hasSorry then Lean.throwError m!"{name}: recovery in definition"
    | _ => Lean.throwError m!"{name}: expected theorem or definition"
