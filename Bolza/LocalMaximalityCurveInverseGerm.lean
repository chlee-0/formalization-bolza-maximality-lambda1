/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveTensorDifferentiable
public import Bolza.LocalMaximalityInverseGerm
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveInverseGerm
open Topology Set Filter Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityChartFields LocalMaximalityCurveTensorAction
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "T" => LocalMaximalityModelMetric.tangentEquiv
variable (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover)
/-- The literal actual inverse has its original scalar-minus-tensor formula on every fiber. -/
theorem inverse_apply (hs : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1) :
    letI := ThinPartRealModel.chartedSpace Space
    ∀ (p : Space) (v : TangentSpace P p),
      (realDistortion mu hc cover hs p).symm v=
        (1-‖BeltramiEnergy.selected cover mu p‖^2)⁻¹ • (v-realTensor mu hc cover p v) := by
  letI := ThinPartRealModel.chartedSpace Space
  intro p v
  change (T p).symm ((1-‖BeltramiEnergy.selected cover mu p‖^2)⁻¹ •
      (T p v-BeltramiTensor.tensor mu cover p (T p v)))=
    (1-‖BeltramiEnergy.selected cover mu p‖^2)⁻¹ •
      (v-(T p).symm (BeltramiTensor.tensor mu cover p (T p v)))
  simp only [map_smul,map_sub,(T p).symm_apply_apply]

variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
  (phi : Space → ℝ) (hsmall : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1)

variable (Γ0 Γh : Subgroup (ℍ ≃ᵢ ℍ)) (pr0 prh : ℍ → Space)
  (e0 : Ambient Γ0 ≃ₜ Space) (eh : Ambient Γh ≃ₜ Space)
  (ep0 : ∀ z,e0 (ambientProjection Γ0 z)=pr0 z)
  (eph : ∀ z,eh (ambientProjection Γh z)=prh z)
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
include phi hc hr hbase hsmall ep0 eph sm0 smh hg0 hgh in
/-- The actual selected squared norm is smooth through chart covariance, including coefficient zero. -/
theorem denominator_smooth :
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    ContMDiff P 𝓘(ℝ,ℝ) ∞ (fun p => 1-‖BeltramiEnergy.selected cover mu p‖^2) := by
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  intro p
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  let c := chart i k
  let m := LocalMaximalityCurveMu.chartValue mu i k
  have hm := LocalMaximalityCurveMu.mu_smooth (g0 := g0) mu hc cover rho hr hbase phi hsmall
    Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh i k
  have hr : ContDiffOn ℝ ∞ (fun z => (m z).re) c.target :=
    Complex.reCLM.contDiff.comp_contDiffOn hm
  have hi : ContDiffOn ℝ ∞ (fun z => (m z).im) c.target :=
    Complex.imCLM.contDiff.comp_contDiffOn hm
  have hd : ContDiffOn ℝ ∞ (fun z => 1-Complex.normSq (m z)) c.target := by
    simpa only [Complex.normSq_apply,pow_two] using
      contDiffOn_const.sub ((hr.pow 2).add (hi.pow 2))
  have hraw : ContMDiffAt P 𝓘(ℝ,ℝ) ∞ (fun q => 1-Complex.normSq (m (c q))) p :=
    ((hd _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).contMDiffAt.comp p
      ((chart_regular c (chart_mem i k) p hp).of_le (by simp))
  apply hraw.congr_of_eventuallyEq
  filter_upwards [c.open_source.mem_nhds hp] with q hq
  have he : m (c q)=mu i k ⟨q,hq⟩ := by
    change LocalMaximalityCurveMu.chartValue mu i k (c q)=_
    rw [LocalMaximalityCurveMu.chartValue,dif_pos (c.map_source hq)]
    change mu i k ⟨c.symm (c q),c.map_target (c.map_source hq)⟩=_
    simp only [c.left_inv hq]
  change 1-‖BeltramiEnergy.selected cover mu q‖^2=1-Complex.normSq (m (c q))
  rw [BeltramiEnergy.selected_norm_in_chart cover mu hc i k q hq,he,
    Complex.normSq_eq_norm_sq]

include phi hc hr hbase hsmall ep0 eph sm0 smh hg0 hgh in
/-- Actual geometry derives inverse-distortion admission for EVERY merely differentiable total field germ. -/
theorem inverse_differentiable :
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    ∀ (p : Space) (Y : (q : Space) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
      MDifferentiableAt P (P).tangent (fun q =>
        (⟨q,(realDistortion mu hc cover hsmall q).symm (Y q)⟩ : TangentBundle P Space)) p := by
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  intro p Y hY
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  have hBY := (LocalMaximalityCurveTensorDifferentiable.differentiable_transport (g0 := g0)
    mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh i k p hp Y hY).1
  have hd0 := (denominator_smooth (g0 := g0) mu hc cover rho hr hbase phi hsmall
    Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh p).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt P 𝓘(ℝ,ℝ)
      (fun q => (1-‖BeltramiEnergy.selected cover mu q‖^2)⁻¹) p :=
    (differentiableAt_inv (InverseMetric.denominator_pos _ (hsmall p)).ne').mdifferentiableAt.comp p hd0
  exact LocalMaximalityInverseGerm.inverse_differentiable (realTensor mu hc cover)
    (realDistortion mu hc cover hsmall) _ (inverse_apply mu hc cover hsmall) p Y hd hY hBY
end Bolza.LocalMaximalityCurveInverseGerm
run_cmd do
  for n in [``Bolza.LocalMaximalityCurveInverseGerm.inverse_apply,
      ``Bolza.LocalMaximalityCurveInverseGerm.denominator_smooth,
      ``Bolza.LocalMaximalityCurveInverseGerm.inverse_differentiable] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
