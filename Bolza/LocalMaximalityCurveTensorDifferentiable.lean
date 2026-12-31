/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveTensorAction
public import Bolza.LocalMaximalityChartDifferentiable
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveTensorDifferentiable
open Topology Set Filter Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityChartFields LocalMaximalityCurveTensorAction
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "T" => LocalMaximalityModelMetric.tangentEquiv
variable (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover)
/-- The SAME actual distortion is Id plus the SAME transported tensor on every fiber. -/
theorem distortion_add (hs : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1) :
    letI := ThinPartRealModel.chartedSpace Space
    ∀ (p : Space) (v : TangentSpace P p),
      realDistortion mu hc cover hs p v=v+realTensor mu hc cover p v := by
  letI := ThinPartRealModel.chartedSpace Space
  intro p v
  apply (T p).injective
  rw [map_add]
  change T p ((T p).symm (T p v+BeltramiTensor.tensor mu cover p (T p v)))=
    T p v+T p ((T p).symm (BeltramiTensor.tensor mu cover p (T p v)))
  simp only [(T p).apply_symm_apply]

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
/-- Actual covers derive preservation of EVERY merely differentiable total field germ.
No desired tensor/action regularity or differentiability-preservation premise is supplied. -/
theorem differentiable_transport (i : Bool) (k : Kind) :
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    ∀ p∈(chart i k).source, ∀ (Y : (q : Space) → TangentSpace P q),
      MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
      MDifferentiableAt P (P).tangent (fun q => (⟨q,realTensor mu hc cover q (Y q)⟩ : TangentBundle P Space)) p ∧
      MDifferentiableAt P (P).tangent (fun q => (⟨q,realDistortion mu hc cover hsmall q (Y q)⟩ : TangentBundle P Space)) p := by
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  have hmu := LocalMaximalityCurveMu.mu_smooth (g0 := g0) mu hc cover rho hr hbase phi hsmall
    Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh i k
  intro p hp Y hY
  let c := chart i k
  let m := LocalMaximalityCurveMu.chartValue mu i k
  have hmz : DifferentiableAt ℝ m (c p) :=
    ((hmu _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)
  have hm : MDifferentiableAt P C (fun q => m (c q)) p :=
    hmz.mdifferentiableAt.comp p ((chart_regular c (chart_mem i k) p hp).mdifferentiableAt (by simp))
  have hraw := LocalMaximalityChartDifferentiable.coefficient_field_differentiable
    c (chart_mem i k) (fun q => m (c q)) p hp hm Y hY
  have he (q : Space) (hq : q∈c.source) : m (c q)=mu i k ⟨q,hq⟩ := by
    change LocalMaximalityCurveMu.chartValue mu i k (c q)=_
    rw [LocalMaximalityCurveMu.chartValue,dif_pos (c.map_source hq)]
    change mu i k ⟨c.symm (c q),c.map_target (c.map_source hq)⟩=_
    simp only [c.left_inv hq]
  have hB : MDifferentiableAt P (P).tangent
      (fun q => (⟨q,realTensor mu hc cover q (Y q)⟩ : TangentBundle P Space)) p := by
    apply hraw.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    apply congrArg (fun t : TangentSpace P q => (⟨q,t⟩ : TangentBundle P Space))
    have H := tensor_field mu hc cover i k q hq (show ℂ from mfderiv P C c q (Y q))
    rw [field_left c (chart_mem i k) q hq (Y q)] at H
    rw [he q hq]
    exact H
  refine ⟨hB,?_⟩
  have hsum := mdifferentiableAt_add_section hY hB
  apply hsum.congr_of_eventuallyEq
  filter_upwards [] with q
  apply congrArg (fun t : TangentSpace P q => (⟨q,t⟩ : TangentBundle P Space))
  change realDistortion mu hc cover hsmall q (Y q)=Y q+realTensor mu hc cover q (Y q)
  exact distortion_add mu hc cover hsmall q (Y q)
end Bolza.LocalMaximalityCurveTensorDifferentiable
run_cmd do
  for n in [``Bolza.LocalMaximalityCurveTensorDifferentiable.distortion_add,
      ``Bolza.LocalMaximalityCurveTensorDifferentiable.differentiable_transport] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
