/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveCodazzi
public import Bolza.LocalMaximalityMetricRescale
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveUnscaledMetric
open Topology Set Filter Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityChartFields LocalMaximalityCurveTensorAction
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "T" => LocalMaximalityModelMetric.tangentEquiv
variable (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
  (phi : Space → ℝ) (hsmall : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1)

/-- The literal unscaled metric, pulled back by the EXISTING actual distortion. -/
def unscaled :
    letI := ThinPartRealModel.chartedSpace Space
    RiemannianBundle (fun p : Space => TangentSpace P p) := by
  letI := ThinPartRealModel.chartedSpace Space
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  exact LocalMaximalityDeformedMetric.bundle (realDistortion mu hc cover hsmall)
    (fun _ => 1) (fun _ => zero_lt_one)

/-- Its exact pairing retains the actual baseline metric and the SAME actual A. -/
theorem unscaled_pairing :
    letI := ThinPartRealModel.chartedSpace Space
    ∀ (p : Space) (v w : TangentSpace P p),
      (unscaled (g0 := g0) mu hc cover hsmall).g.inner p v w=
        (LocalMaximalityModelMetric.bundle (gC := g0)).g.inner p
          (realDistortion mu hc cover hsmall p v) (realDistortion mu hc cover hsmall p w) := by
  letI := ThinPartRealModel.chartedSpace Space
  intro p v w
  change (1 : ℝ) * (LocalMaximalityModelMetric.bundle (gC := g0)).g.inner p
    (realDistortion mu hc cover hsmall p v) (realDistortion mu hc cover hsmall p w) = _
  exact one_mul _

/-- The installed TARGET metric is exp(2phi) times this literal unscaled metric. -/
theorem target_pairing :
    letI := ThinPartRealModel.chartedSpace Space
    ∀ (p : Space) (v w : TangentSpace P p),
      (LocalMaximalityModelMetric.bundle (gC :=
        LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall)).g.inner p v w=
      Real.exp (2*phi p)*(unscaled (g0 := g0) mu hc cover hsmall).g.inner p v w := by
  letI := ThinPartRealModel.chartedSpace Space
  intro p v w
  rw [unscaled_pairing]
  change Real.exp (2*phi p) * g0.g.inner p
    (LocalMaximalityCurveMetric.distortion mu hc cover hsmall p (T p v))
    (LocalMaximalityCurveMetric.distortion mu hc cover hsmall p (T p w)) =
      Real.exp (2*phi p) * g0.g.inner p
        (T p ((T p).symm (LocalMaximalityCurveMetric.distortion mu hc cover hsmall p (T p v))))
        (T p ((T p).symm (LocalMaximalityCurveMetric.distortion mu hc cover hsmall p (T p w))))
  rw [ContinuousLinearEquiv.apply_symm_apply,ContinuousLinearEquiv.apply_symm_apply]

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
/-- Actual target metric regularity and literal phi smoothness derive unscaled metric regularity. -/
theorem unscaled_smooth :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := unscaled (g0 := g0) mu hc cover hsmall
    IsContMDiffRiemannianBundle P ∞ Plane (fun p : Space => TangentSpace P p) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  have sp0 := LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0
  have sph := LocalMaximalityCurveDensityTransport.sourceCover_surjective Γh prh eh eph
  have hf := LocalMaximalityCurvePhi.phi_smooth (g0 := g0)
    mu hc cover rho hr hbase phi hsmall pr0 prh sm0 smh hg0 hgh sp0 sph
  let h := LocalMaximalityModelMetric.bundle (gC :=
    LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall)
  have hh : letI := h
      IsContMDiffRiemannianBundle P ∞ Plane (fun p : Space => TangentSpace P p) := by
    letI := h
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle prh smh
      (LocalMaximalityCurveDensityRegularity.cover_isometry
        (LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall) prh smh hgh) sph
    exact IsContMDiffRiemannianBundle.of_le (show (∞ : ℕ∞ω)≤ω by simp)
  exact LocalMaximalityMetricRescale.smooth_of_conformal
    (g := unscaled (g0 := g0) mu hc cover hsmall) h phi hf hh
    (target_pairing (g0 := g0) mu hc cover phi hsmall)
end Bolza.LocalMaximalityCurveUnscaledMetric
run_cmd do
  for n in [``Bolza.LocalMaximalityCurveUnscaledMetric.unscaled,
      ``Bolza.LocalMaximalityCurveUnscaledMetric.unscaled_pairing,
      ``Bolza.LocalMaximalityCurveUnscaledMetric.target_pairing,
      ``Bolza.LocalMaximalityCurveUnscaledMetric.unscaled_smooth] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
