/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityModelSourceTrial
public import Bolza.LocalMaximalityCurveModelVolume

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveSourceTrial
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set MeasureTheory Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  [IsContinuousRiemannianBundle ℂ (fun p : Space => TangentSpace C p)]
variable (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w = FrameChange.assembledMetric cover rho p v w)
  (phi : Space → ℝ) (hsmall : ∀ p,‖BeltramiEnergy.selected cover mu p‖ < 1)
  (hmeas : Measurable (LocalMaximalityCurveVolume.areaRatio mu cover phi))
local notation "gH" => LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall
local notation "r" => LocalMaximalityCurveVolume.areaRatio mu cover phi
local notation "ν0" => LocalMaximalityCurveModelVolume.realAtlasVolume g0
local notation "νH" => LocalMaximalityCurveModelVolume.realAtlasVolume gH

include hr hbase in
/-- Positivity of rho is derived from the actual positive baseline metric law. -/
theorem rho_pos (i : Bool) (k : Kind) (p : FrameRegularity.Patch i k) : 0 < rho i k p := by
  let v := (LocalConformalFrame.coordinates i k p.val p.property).symm (1 : ℂ)
  have hv : v ≠ 0 := (LocalConformalFrame.coordinates i k p.val p.property).symm.map_ne_zero_iff.mpr one_ne_zero
  have H := g0.g.pos p.val v hv
  rw [hbase,FrameChange.assembledMetric_in_chart cover rho hr i k p.val p.property,
    LocalConformalFrame.metric_apply] at H
  simpa only [v,ContinuousLinearEquiv.apply_symm_apply,Complex.inner,Complex.one_re,Complex.one_im,
    map_one,mul_one,mul_zero,add_zero] using H

include hr hbase hmeas in
theorem integral_scale (F : Space → ℝ) : (∫ p,F p ∂νH) = ∫ p,r p * F p ∂ν0 := by
  rw [LocalMaximalityCurveModelVolume.realAtlasVolume_scale mu hc cover rho hr hbase phi hsmall hmeas]
  have hm : Measurable (fun p => ENNReal.ofReal (r p)) := ENNReal.measurable_ofReal.comp hmeas
  rw [integral_withDensity_eq_integral_toReal_smul (μ := ν0) (f := fun p => ENNReal.ofReal (r p)) hm
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun p => (ENNReal.ofReal (r p)).toReal • F p) = (fun p => r p * F p) := by
    funext p
    rw [ENNReal.toReal_ofReal (LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall p).le,smul_eq_mul]
  rw [he]

include hr hbase hmeas in
theorem integrable_scale (F : Space → ℝ) : Integrable F νH ↔ Integrable (fun p => r p * F p) ν0 := by
  rw [LocalMaximalityCurveModelVolume.realAtlasVolume_scale mu hc cover rho hr hbase phi hsmall hmeas]
  have hm : Measurable (fun p => ENNReal.ofReal (r p)) := ENNReal.measurable_ofReal.comp hmeas
  rw [integrable_withDensity_iff_integrable_smul' (μ := ν0) (f := fun p => ENNReal.ofReal (r p)) hm
      (Filter.Eventually.of_forall (fun _ => ENNReal.ofReal_lt_top))]
  have he : (fun p => (ENNReal.ofReal (r p)).toReal • F p) = (fun p => r p * F p) := by
    funext p
    rw [ENNReal.toReal_ofReal (LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall p).le,smul_eq_mul]
  rw [he]

variable (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (h : LocalDisjoint Γ) (pr : ℍ → Space)
  (e : Ambient Γ ≃ₜ Space) (ep : ∀ z,e (ambientProjection Γ z)=pr z)
  (sm : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph C P ω pr)
  (hg : ∀ (z : ℍ) (v w : TangentSpace C z),
      (LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall).g.inner (pr z)
        (mfderiv C C pr z v) (mfderiv C C pr z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
  (A : ThinPartAmbientL2.Cover Γ h)
local notation "μ" => ThinPartSourceVolume.metricVolume Γ h e
variable {J : Type*} (s : Finset J) (a b : J → ℕ) (c : J → Fin 2)
local notation "F" => TrialDifferential.values s a b c
local notation "X" => fun (u : J → ℝ) p => LocalMaximalityCurveMetric.gradient mu cover phi p (IntrinsicTrial.gradient s a b c cover rho u p)

-- These construction proofs can disappear from literal gradient/integral result types.
-- Later proofs still use the actual positive compatible metric.
include hc hsmall

include sm hg in
/-- A closed pointwise bridge keeps the actual cover isometry in the pulled metric. -/
theorem source_isometry (z : ℍ) (v w : TangentSpace C z) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI := LocalMaximalityModelMetric.bundle (gC := gH)
    inner ℝ (mfderiv C P pr z v) (mfderiv C P pr z w) =
      upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  have hd : (LocalMaximalityModelMetric.tangentEquiv (pr z)).toContinuousLinearMap.comp
      (mfderiv C P pr z) = mfderiv C C pr z := by
    rw [LocalMaximalityModelMetric.tangentEquiv_coe]
    have H := mfderiv_comp z
      (ThinPartRealModel.identity_to_complex.mdifferentiableAt (by simp))
      (sm.mdifferentiable (by simp) z)
    exact H.symm
  have hv (u : TangentSpace C z) : LocalMaximalityModelMetric.tangentEquiv (pr z)
      (mfderiv C P pr z u) = mfderiv C C pr z u := congrArg (fun L => L u) hd
  rw [LocalMaximalityModelMetric.inner_eq (gC := gH),hv,hv]
  exact hg z v w

run_cmd do
  let info ← Lean.getConstInfo ``Bolza.LocalMaximalityCurveSourceTrial.source_isometry
  if info.type.hasSorry then
    let rec report (e : Lean.Expr) : Lean.Elab.Command.CommandElabM Unit := do
      match e with
      | .forallE name domain body _ =>
        if domain.hasSorry then
          Lean.logInfo m!"recovery in binder {name}: {repr domain}"
        report body
      | result =>
        if result.hasSorry then
          Lean.logInfo m!"recovery in result: {repr result}"
    report info.type
    Lean.throwError "source_isometry type contains a recovery sorry"
  match info with
  | .thmInfo thm =>
    if thm.value.hasSorry then
      Lean.throwError "source_isometry proof contains a recovery sorry"
  | _ => Lean.throwError "source_isometry is not a theorem"

local notation "Hcover" => (fun z v w => source_isometry
  (mu := mu) (hc := hc) (cover := cover) (phi := phi) (hsmall := hsmall) (pr := pr) (sm := sm) (hg := hg) z v w)

/-- Literal analytic raw curve trials enter the genuine stronger source domain. -/
def element (u : J → ℝ) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gH)
    (ThinPartSourceOperator.laplace Γ h pr e ep sm Hcover A).domain := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  exact LocalMaximalityModelSourceTrial.element (M := Space) (gC := gH) Γ h pr e ep sm
    Hcover A (F u) ((TrialDifferential.smooth_values s a b c u).of_le (by simp))

include h pr ep sm hg hr hbase hmeas in
/-- The operator's source measure is the proved weighted native baseline volume. -/
theorem source_volume :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gH)
    μ = (ν0).withDensity (fun p => ENNReal.ofReal (r p)) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  rw [← LocalMaximalityModelSourceTrial.native_volume (gC := gH) Γ h pr e ep sm Hcover]
  exact LocalMaximalityCurveModelVolume.realAtlasVolume_scale mu hc cover rho hr hbase phi hsmall hmeas

theorem element_ae (u : J → ℝ) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gH)
    ∀ᵐ p ∂μ,(element mu hc cover phi hsmall Γ h pr e ep sm hg A s a b c u : Lp ℝ 2 μ) p = F u p := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  exact LocalMaximalityModelSourceTrial.element_ae (gC := gH) Γ h pr e ep sm Hcover A (F u)
    ((TrialDifferential.smooth_values s a b c u).of_le (by simp))

include h pr ep sm hg hr hbase in
theorem gradient_eq (u : J → ℝ) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gH)
    ThinPartSourceSmooth.gradient Γ h e (F u) =
      fun p => (LocalMaximalityModelMetric.tangentEquiv p).symm (X u p) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  exact LocalMaximalityModelSourceTrial.gradient_eq (gC := gH) Γ h pr e ep sm Hcover (F u)
    ((TrialDifferential.smooth_values s a b c u).of_le (by simp)) (X u)
    (fun p v => LocalMaximalityCurveMetric.trial_gradient_pair (g0 := g0) mu hc cover rho hr hbase phi hsmall
      s a b c (rho_pos (g0 := g0) cover rho hr hbase) u p v)

include h pr ep sm hg in
theorem finite_native_volume : IsFiniteMeasure νH := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  change IsFiniteMeasure (ThinPartSourceAtlasVolume.atlasVolume (M := Space))
  rw [LocalMaximalityModelSourceTrial.native_volume (gC := gH) Γ h pr e ep sm Hcover]
  exact LocalMaximalityModelSourceTrial.finite_volume (gC := gH) Γ h pr e ep sm Hcover

include h pr ep sm hg hr hbase hmeas in
theorem mass_integrable (u : J → ℝ) : Integrable (fun p => r p * (fun p => (F u p)^2) p) ν0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  apply (integrable_scale mu hc cover rho hr hbase phi hsmall hmeas (fun p => (F u p)^2)).mp
  exact LocalMaximalityModelSourceTrial.mass_integrable (gC := gH) Γ h pr e ep sm Hcover (F u)
    ((TrialDifferential.smooth_values s a b c u).of_le (by simp))

include h pr ep sm hg hr hbase hmeas in
theorem moment_integrable (u : J → ℝ) : Integrable (fun p => r p * (F u) p) ν0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  apply (integrable_scale mu hc cover rho hr hbase phi hsmall hmeas (F u)).mp
  exact LocalMaximalityModelSourceTrial.moment_integrable (gC := gH) Γ h pr e ep sm Hcover (F u)
    ((TrialDifferential.smooth_values s a b c u).of_le (by simp))

include h pr ep sm hg hr hbase hmeas in
theorem mass_formula (u : J → ℝ) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gH)
    ‖(element mu hc cover phi hsmall Γ h pr e ep sm hg A s a b c u : Lp ℝ 2 μ)‖^2 =
      ∫ p,r p * (F u p)^2 ∂ν0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  have H := LocalMaximalityModelSourceTrial.mass_formula (gC := gH) Γ h pr e ep sm Hcover A (F u)
    ((TrialDifferential.smooth_values s a b c u).of_le (by simp))
  exact H.trans (integral_scale mu hc cover rho hr hbase phi hsmall hmeas (fun p => (F u p)^2))

include h pr ep sm hg hr hbase hmeas in
theorem moment_formula (u : J → ℝ) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gH)
    (∫ p,(element mu hc cover phi hsmall Γ h pr e ep sm hg A s a b c u : Lp ℝ 2 μ) p ∂μ) =
      ∫ p,r p * F u p ∂ν0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  have H := LocalMaximalityModelSourceTrial.moment_formula (gC := gH) Γ h pr e ep sm Hcover A (F u)
    ((TrialDifferential.smooth_values s a b c u).of_le (by simp))
  exact H.trans (integral_scale mu hc cover rho hr hbase phi hsmall hmeas (F u))

include h pr ep sm hg hr hbase hmeas in
theorem energy_formula (u : J → ℝ) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := gH)
    inner ℝ ((ThinPartSourceOperator.laplace Γ h pr e ep sm Hcover A)
      (element mu hc cover phi hsmall Γ h pr e ep sm hg A s a b c u))
      (element mu hc cover phi hsmall Γ h pr e ep sm hg A s a b c u : Lp ℝ 2 μ) =
      ∫ p,BeltramiEnergy.density cover mu s a b c rho u p ∂ν0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  have H := LocalMaximalityModelSourceTrial.energy_formula (gC := gH) Γ h pr e ep sm Hcover A (F u)
    ((TrialDifferential.smooth_values s a b c u).of_le (by simp)) (X u)
    (fun p v => LocalMaximalityCurveMetric.trial_gradient_pair (g0 := g0) mu hc cover rho hr hbase phi hsmall
      s a b c (rho_pos (g0 := g0) cover rho hr hbase) u p v)
  refine H.trans ((integral_scale mu hc cover rho hr hbase phi hsmall hmeas _).trans ?_)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall (fun p => by
    dsimp only
    letI : RiemannianBundle (fun p : Space => TangentSpace C p) := gH
    change r p * inner ℝ (X u p) (X u p) = _
    rw [real_inner_self_eq_norm_sq]
    exact LocalMaximalityCurveMetric.trial_energy (g0 := g0) mu hc cover rho hr hbase phi hsmall
      s a b c (rho_pos (g0 := g0) cover rho hr hbase) u p)

include h pr ep sm hg hr hbase hmeas in
theorem energy_integrable (u : J → ℝ) :
    Integrable (fun p => BeltramiEnergy.density cover mu s a b c rho u p) ν0 := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := gH)
  have H := LocalMaximalityModelSourceTrial.energy_integrable (gC := gH) Γ h pr e ep sm Hcover (F u)
    ((TrialDifferential.smooth_values s a b c u).of_le (by simp)) (X u)
    (fun p v => LocalMaximalityCurveMetric.trial_gradient_pair (g0 := g0) mu hc cover rho hr hbase phi hsmall
      s a b c (rho_pos (g0 := g0) cover rho hr hbase) u p v)
  have hi := (integrable_scale mu hc cover rho hr hbase phi hsmall hmeas _).mp H
  exact hi.congr (Filter.Eventually.of_forall (fun p => by
    dsimp only
    letI : RiemannianBundle (fun p : Space => TangentSpace C p) := gH
    change r p * inner ℝ (X u p) (X u p) = _
    rw [real_inner_self_eq_norm_sq]
    exact LocalMaximalityCurveMetric.trial_energy (g0 := g0) mu hc cover rho hr hbase phi hsmall
      s a b c (rho_pos (g0 := g0) cover rho hr hbase) u p))
end Bolza.LocalMaximalityCurveSourceTrial
