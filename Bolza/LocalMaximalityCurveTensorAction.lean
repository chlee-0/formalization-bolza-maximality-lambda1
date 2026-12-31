/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveMu
public import Bolza.LocalMaximalityChartAction
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveTensorAction
open Topology Set Filter Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityChartFields
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "T" => LocalMaximalityModelMetric.tangentEquiv
/-- The EXISTING literal Beltrami tensor transported through the actual identity-model derivative. -/
def realTensor (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
    (cover : MeasurableFrame.Cover) (p : Space) :
    letI := ThinPartRealModel.chartedSpace Space
    TangentSpace P p →L[ℝ] TangentSpace P p := by
  letI := ThinPartRealModel.chartedSpace Space
  exact (T p).symm.toContinuousLinearMap.comp
    ((LocalMaximalityCurveMetric.tensorMap mu hc cover p).comp (T p).toContinuousLinearMap)
/-- The SAME actual distortion, conjugated through T; it is not a Riesz operator. -/
def realDistortion (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
    (cover : MeasurableFrame.Cover) (hs : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1) (p : Space) :
    letI := ThinPartRealModel.chartedSpace Space
    TangentSpace P p ≃L[ℝ] TangentSpace P p := by
  letI := ThinPartRealModel.chartedSpace Space
  exact (T p).trans ((LocalMaximalityCurveMetric.distortion mu hc cover hs p).trans (T p).symm)

variable (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover)
/-- The literal tensor acts on every actual coordinate vector by mu times conjugation. -/
theorem tensor_field (i : Bool) (k : Kind) (p : Space) (hp : p∈(chart i k).source) (v : ℂ) :
    letI := ThinPartRealModel.chartedSpace Space
    realTensor mu hc cover p (field (chart i k) v p)=
      field (chart i k) (mu i k ⟨p,hp⟩*conj v) p := by
  letI := ThinPartRealModel.chartedSpace Space
  apply (T p).injective
  change T p ((T p).symm (LocalMaximalityCurveMetric.tensorMap mu hc cover p
    (T p (field (chart i k) v p))))=_
  rw [(T p).apply_symm_apply,field_model (chart i k) (chart_mem i k) v p hp,
    field_model (chart i k) (chart_mem i k) _ p hp]
  change BeltramiTensor.tensor mu cover p ((LocalConformalFrame.coordinates i k p hp).symm v)=_
  rw [BeltramiTensor.tensor_in_chart mu hc cover i k p hp]
  change BeltramiTensor.localTensor i k p hp (mu i k ⟨p,hp⟩)
    ((LocalConformalFrame.coordinates i k p hp).symm v)=
      (LocalConformalFrame.coordinates i k p hp).symm (mu i k ⟨p,hp⟩*conj v)
  apply (LocalConformalFrame.coordinates i k p hp).injective
  simp only [BeltramiTensor.coordinates_local,ContinuousLinearEquiv.apply_symm_apply]
/-- The actual tensor matrix in the unnormalized coordinate basis, including mu=0. -/
theorem tensor_units (i : Bool) (k : Kind) (p : Space) (hp : p∈(chart i k).source) :
    letI := ThinPartRealModel.chartedSpace Space
    let c := chart i k
    let m := mu i k ⟨p,hp⟩
    realTensor mu hc cover p (field c 1 p)=m.re • field c 1 p+m.im • field c I p ∧
    realTensor mu hc cover p (field c I p)=m.im • field c 1 p-m.re • field c I p := by
  letI := ThinPartRealModel.chartedSpace Space
  have h (v : ℂ) : field (chart i k) v p=v.re • field (chart i k) 1 p+v.im • field (chart i k) I p := by
    simpa only [field_forward (chart i k) (chart_mem i k) v p hp] using
      field_span (chart i k) (chart_mem i k) p hp (field (chart i k) v p)
  dsimp only
  constructor
  · rw [tensor_field mu hc cover i k p hp 1,h]
    simp
  · rw [tensor_field mu hc cover i k p hp I,h]
    simp [Complex.mul_re,Complex.mul_im,sub_eq_add_neg,neg_smul]
/-- The transported actual distortion acts by Id+B in the same chart. -/
theorem distortion_field (hs : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1)
    (i : Bool) (k : Kind) (p : Space) (hp : p∈(chart i k).source) (v : ℂ) :
    letI := ThinPartRealModel.chartedSpace Space
    realDistortion mu hc cover hs p (field (chart i k) v p)=
      field (chart i k) (v+mu i k ⟨p,hp⟩*conj v) p := by
  letI := ThinPartRealModel.chartedSpace Space
  apply (T p).injective
  change T p ((T p).symm (T p (field (chart i k) v p)+
    BeltramiTensor.tensor mu cover p (T p (field (chart i k) v p))))=_
  rw [(T p).apply_symm_apply,
    field_model (chart i k) (chart_mem i k) v p hp,
    field_model (chart i k) (chart_mem i k) _ p hp,
    BeltramiTensor.tensor_in_chart mu hc cover i k p hp]
  change (LocalConformalFrame.coordinates i k p hp).symm v+
    BeltramiTensor.localTensor i k p hp (mu i k ⟨p,hp⟩)
      ((LocalConformalFrame.coordinates i k p hp).symm v)=
    (LocalConformalFrame.coordinates i k p hp).symm (v+mu i k ⟨p,hp⟩*conj v)
  apply (LocalConformalFrame.coordinates i k p hp).injective
  simp only [map_add,BeltramiTensor.coordinates_local,ContinuousLinearEquiv.apply_symm_apply]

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
/-- Actual cover geometry derives smooth literal tensor/distortion action on all smooth chart inputs.
No tensor action, regularity, Borel, connection or harmonic correctness premise is supplied. -/
theorem smooth_transport (i : Bool) (k : Kind) :
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    ∀ (f : ℂ → ℂ),ContDiffOn ℝ ∞ f (chart i k).target → ∀ p∈(chart i k).source,
      ContMDiffAt P (P).tangent ∞ (fun q => (⟨q,realTensor mu hc cover q
        (field (chart i k) (f ((chart i k) q)) q)⟩ : TangentBundle P Space)) p ∧
      ContMDiffAt P (P).tangent ∞ (fun q => (⟨q,realDistortion mu hc cover hsmall q
        (field (chart i k) (f ((chart i k) q)) q)⟩ : TangentBundle P Space)) p := by
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  have hm := LocalMaximalityCurveMu.mu_smooth (g0 := g0) mu hc cover rho hr hbase phi hsmall
    Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh i k
  intro f hf p hp
  let c := chart i k
  let m := LocalMaximalityCurveMu.chartValue mu i k
  have hchart : ContMDiffAt P C ∞ c p := (chart_regular c (chart_mem i k) p hp).of_le (by simp)
  have hconj : ContDiffOn ℝ ∞ (fun z => conj (f z)) c.target :=
    Complex.conjCLE.contDiff.comp_contDiffOn hf
  have hmulf : ContDiffOn ℝ ∞ (fun z => m z*conj (f z)) c.target := hm.mul hconj
  have hsumf : ContDiffOn ℝ ∞ (fun z => f z+m z*conj (f z)) c.target := hf.add hmulf
  have hmul : ContMDiffAt P C ∞ (fun q => m (c q)*conj (f (c q))) p :=
    (((hmulf _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).contMDiffAt).comp p hchart
  have hsum : ContMDiffAt P C ∞ (fun q => f (c q)+m (c q)*conj (f (c q))) p :=
    (((hsumf _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).contMDiffAt).comp p hchart
  have hB := LocalMaximalityChartAction.variable_field_regular c (chart_mem i k) _ p hp hmul
  have hA := LocalMaximalityChartAction.variable_field_regular c (chart_mem i k) _ p hp hsum
  have he (q : Space) (hq : q∈c.source) : m (c q)=mu i k ⟨q,hq⟩ := by
    change LocalMaximalityCurveMu.chartValue mu i k (c q)=_
    rw [LocalMaximalityCurveMu.chartValue,dif_pos (c.map_source hq)]
    change mu i k ⟨c.symm (c q),c.map_target (c.map_source hq)⟩=_
    simp only [c.left_inv hq]
  constructor
  · apply hB.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    apply congrArg (fun t : TangentSpace P q => (⟨q,t⟩ : TangentBundle P Space))
    rw [tensor_field mu hc cover i k q hq,he q hq]
  · apply hA.congr_of_eventuallyEq
    filter_upwards [c.open_source.mem_nhds hp] with q hq
    apply congrArg (fun t : TangentSpace P q => (⟨q,t⟩ : TangentBundle P Space))
    rw [distortion_field mu hc cover hsmall i k q hq,he q hq]
end Bolza.LocalMaximalityCurveTensorAction
run_cmd do
  for n in [``Bolza.LocalMaximalityCurveTensorAction.realTensor,
      ``Bolza.LocalMaximalityCurveTensorAction.realDistortion,
      ``Bolza.LocalMaximalityCurveTensorAction.tensor_field,
      ``Bolza.LocalMaximalityCurveTensorAction.tensor_units,
      ``Bolza.LocalMaximalityCurveTensorAction.distortion_field,
      ``Bolza.LocalMaximalityCurveTensorAction.smooth_transport] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
