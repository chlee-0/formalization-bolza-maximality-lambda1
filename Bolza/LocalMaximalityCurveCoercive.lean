/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveForms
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
namespace Bolza.LocalMaximalityCurveCoercive
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set MeasureTheory Bundle
open scoped Manifold ContDiff UpperHalfPlane ENNReal InnerProductSpace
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


/-- The actual nonlinear energy on the complete baseline graph constructs A with its
actual reference inverse, graph-dual remainder and weak residual estimate. -/
theorem coercive_transport (A0 : ThinPartAmbientL2.Cover Γ0 h0) (Ah : ThinPartAmbientL2.Cover Γh hh) :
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
  let W0 := LocalMaximalitySourceMeanZero.meanZero Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : CompleteSpace W0 := LocalMaximalitySourceMeanZero.meanZero_complete Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let F0 := LocalMaximalitySourceCoercive.reference Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let D0 := LocalMaximalitySourceRayleigh.energyForm Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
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
  Nontrivial W0 ∧ ∃ (F : H0 ≃L[ℝ] Hh) (Q : CoerciveForm W0),
    (∀ u,(F u).val =ᵐ[μH] u.val ∧ (F u).val =ᵐ[μ0] u.val) ∧
    (∀ u v : W0,F0.form u v=D0 (u : H0) (v : H0)) ∧
    (∀ u v : W0,Integrable (K (u : H0) (v : H0)) μ0 ∧
      Q.form u v=∫ p,K (u : H0) (v : H0) p ∂μ0) ∧
    (∃ b : ℝ,0<b ∧ Q.c=F0.c/b ∧ ∀ u : H0,D0 u u≤b*Dh (F u) (F u)) ∧
    (let S := F0.inverse
     let R := Q.inverse
     let T := Q.operator-F0.operator
     R=S-S.comp (T.comp S)+S.comp (T.comp (R.comp (T.comp S)))) ∧
    (∀ x y : W0,inner ℝ x (Q.inverse y)=inner ℝ x (F0.inverse y)-
      (Q.form-F0.form) (F0.inverse y) (F0.inverse x)+
      inner ℝ ((Q.operator-F0.operator) (F0.inverse x))
        (Q.inverse ((Q.operator-F0.operator) (F0.inverse y)))) ∧
    (∀ x y : W0,|inner ℝ ((Q.operator-F0.operator) (F0.inverse x))
        (Q.inverse ((Q.operator-F0.operator) (F0.inverse y)))| ≤
      ‖(Q.form-F0.form) (F0.inverse x)‖*‖(Q.form-F0.form) (F0.inverse y)‖/Q.c) ∧
    (∀ ell : StrongDual ℝ W0,
      (∀ v : W0,(∫ p,K (Q.solve ell : H0) (v : H0) p ∂μ0)=ell v) ∧
      ‖Q.solve ell‖≤‖ell‖/Q.c ∧
      ∀ trial : W0,‖Q.solve ell-trial‖≤‖ell-Q.form trial‖/Q.c) := by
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
  let W0 := LocalMaximalitySourceMeanZero.meanZero Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  letI : CompleteSpace W0 := LocalMaximalitySourceMeanZero.meanZero_complete Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let F0 := LocalMaximalitySourceCoercive.reference Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  let D0 := LocalMaximalitySourceRayleigh.energyForm Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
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
  have hn : Nontrivial W0 := by
    letI := G0
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hG0 sp0
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    exact LocalMaximalitySourceMeanZero.meanZero_nontrivial Γ0 h0 pr0 e0 ep0 sm0 hG0 A0
  obtain ⟨F,hval,hgrad,hback⟩ := LocalMaximalityCurveGraph.graph_transport mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh Γ0 Γh h0 hh e0 eh ep0 eph A0 Ah
  obtain ⟨c,d,hcfinite,hdfinite,hleforward,hleback⟩ := source_domination mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh Γ0 Γh h0 hh e0 eh ep0 eph
  obtain ⟨b,Q,hb,hQc,hcompare,hform⟩ := LocalMaximalitySourceCoerciveTransport.pullback G0 GH
    Γ0 h0 pr0 e0 ep0 sm0 hG0 Γh hh prh eh eph smh hGH A0 Ah hdfinite hleback
    (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall)
    (LocalMaximalityCurveMetricAction.action_pair mu hc cover phi hsmall rho hr hbase) F hback
  have hbaseform (u v : W0) : F0.form u v=D0 (u : H0) (v : H0) := by
    letI := G0
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hG0 sp0
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    exact LocalMaximalitySourceCoercive.reference_apply Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 u v
  have hs0 (u v : W0) : F0.form u v=F0.form v u := by
    rw [hbaseform,hbaseform]
    letI := G0
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0 hG0 sp0
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun y : Space => TangentSpace P y) :=
      IsContMDiffRiemannianBundle.of_le (n := ω) (by simp)
    exact LocalMaximalitySourceRayleigh.energy_symmetric Γ0 h0 pr0 e0 ep0 sm0 hG0 A0 _ _
  have hs (u v : W0) : Q.form u v=Q.form v u := by
    rw [hform,hform]
    exact LocalMaximalitySourceRayleigh.energy_symmetric Γh hh prh eh eph smh hGH Ah _ _
  have hm := areaRatio_measurable mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh sp0 sph
  have hv := source_volume_scale mu hc cover rho hr hbase phi hsmall
    pr0 prh sm0 smh hg0 hgh Γ0 Γh h0 hh e0 eh ep0 eph
  have hp := LocalMaximalityCurveVolume.areaRatio_pos mu cover phi hsmall
  have henergy (u v : H0) : Integrable (K u v) μ0 ∧ Dh (F u) (F v)=∫ p,K u v p ∂μ0 := by
    have H := LocalMaximalitySourceForms.energy_transport GH Γh hh prh eh eph smh hGH Ah sph
      G0 μ0 r hm hp hv (LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall)
      (LocalMaximalityCurveMetricAction.action_pair mu hc cover phi hsmall rho hr hbase)
      (V u) (V v) (F u) (F v) (hgrad u) (hgrad v)
    have he : (fun p => G0.g.inner p
        (r p • LocalMaximalityCurveMetricAction.actionEquiv mu hc cover phi hsmall p (V u p)) (V v p)) = K u v := by
      funext p
      exact LocalMaximalityCurveForms.nonlinear_pairing mu hc cover rho hr hbase phi hsmall p (V u p) (V v p)
    rw [he] at H
    exact H
  refine ⟨hn,F,Q,hval,hbaseform,?_,?_,?_,?_,?_,?_⟩
  · intro u v
    exact ⟨(henergy (u : H0) (v : H0)).1,(hform u v).trans (henergy _ _).2⟩
  · exact ⟨b,hb,hQc,hcompare⟩
  · exact ReferenceResolvent.second_order_operator F0 Q
  · exact ReferenceResolvent.resolvent_pairing F0 Q hs0 hs
  · exact ReferenceResolvent.pairing_error_dual F0 Q
  · intro ell
    refine ⟨?_,Q.norm_solve_le ell,Q.residual_error_le ell⟩
    intro v
    rw [← (henergy (Q.solve ell : H0) (v : H0)).2,← hform]
    exact Q.solve_weak ell v
end Bolza.LocalMaximalityCurveCoercive
run_cmd do
  let i ← Lean.getConstInfo ``Bolza.LocalMaximalityCurveCoercive.coercive_transport
  if i.type.hasSorry then Lean.throwError "coercive_transport: recovery in type"
  match i with
  | .thmInfo t => if t.value.hasSorry then Lean.throwError "coercive_transport: recovery in proof"
  | _ => Lean.throwError "expected theorem"
