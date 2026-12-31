/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveTensorDerivative
public import Bolza.LocalMaximalityChartCovariantDefect
public import Bolza.LocalMaximalityAlternatingFrame
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveCovariantDefect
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
/-- The SAME actual tensorial witness has the uncancelled coordinate defect.
Actual covers derive scalar regularity, the baseline metric and unit connection.
The rank-two frame reduction is used only after the accepted fiber descent. -/
theorem coordinate_transport (i : Bool) (k : Kind) :
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
  letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤ω by simp)
  let B := realTensor mu hc cover
  let c := chart i k
  let R := LocalMaximalityCurveRho.coordinate (g0 := g0) i k
  let m := LocalMaximalityCurveMu.chartValue mu i k
  let a : ℂ → ℝ := fun z => (m z).re
  let b : ℂ → ℝ := fun z => (m z).im
  ∀ p∈c.source,
    let u := fderiv ℝ R (c p) 1/(2*R (c p))
    let v := fderiv ℝ R (c p) Complex.I/(2*R (c p))
    let d0 := fderiv ℝ b (c p) 1-fderiv ℝ a (c p) Complex.I+2*u*b (c p)-2*v*a (c p)
    let d1 := -fderiv ℝ a (c p) 1-fderiv ℝ b (c p) Complex.I-2*u*a (c p)-2*v*b (c p)
    let E0 := field c 1 p
    let E1 := field c Complex.I p
    TensorialAt P Plane (fun Y => LocalMaximalityTensorDerivative.derivative B Y p) p ∧
    ∃ K : TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] TangentSpace P p,
      (∀ v,K v v=0) ∧
      (∀ (X Y : (q : Space) → TangentSpace P q),
        MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P Space)) p →
        MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
        K (X p) (Y p)=
          ThinPartConnectionTransport.connection Space (fun q => B q (Y q)) p (X p)-
          ThinPartConnectionTransport.connection Space (fun q => B q (X q)) p (Y p)-
          B p (ThinPartConnectionTransport.connection Space Y p (X p)-
            ThinPartConnectionTransport.connection Space X p (Y p)) ∧
        ThinPartConnectionTransport.connection Space (fun q => B q (Y q)) p (X p)-
          ThinPartConnectionTransport.connection Space (fun q => B q (X q)) p (Y p)=
          K (X p) (Y p)+B p (VectorField.mlieBracket P X Y p)) ∧
      K E0 E1=d0 • E0+d1 • E1 ∧
      ∀ (V W : TangentSpace P p),
        let zV : ℂ := mfderiv P C c p V
        let zW : ℂ := mfderiv P C c p W
        K V W=(zV.re*zW.im-zV.im*zW.re) • (d0 • E0+d1 • E1) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr0 sm0
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr0 sm0 hg0)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
  let hreg : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤ω by simp)
  letI := hreg
  let B := realTensor mu hc cover
  let c := chart i k
  let R := LocalMaximalityCurveRho.coordinate (g0 := g0) i k
  let m := LocalMaximalityCurveMu.chartValue mu i k
  let a : ℂ → ℝ := fun z => (m z).re
  let b : ℂ → ℝ := fun z => (m z).im
  have hgeom := LocalMaximalityCurveChartConnection.coordinate_connection (g0 := g0)
    cover rho hr hbase Γ0 pr0 e0 ep0 sm0 hg0 i k
  have hmu := LocalMaximalityCurveMu.mu_smooth (g0 := g0) mu hc cover rho hr hbase phi hsmall
    Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh i k
  have hprev := LocalMaximalityCurveTensorDerivative.tensorial_transport (g0 := g0)
    mu hc cover rho hr hbase phi hsmall Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh i k
  have he (q : Space) (hq : q∈c.source) : m (c q)=mu i k ⟨q,hq⟩ := by
    change LocalMaximalityCurveMu.chartValue mu i k (c q)=_
    rw [LocalMaximalityCurveMu.chartValue,dif_pos (c.map_source hq)]
    change mu i k ⟨c.symm (c q),c.map_target (c.map_source hq)⟩=_
    simp only [c.left_inv hq]
  have hunits (q : Space) (hq : q∈c.source) :
      B q (field c 1 q)=a (c q) • field c 1 q+b (c q) • field c Complex.I q ∧
      B q (field c Complex.I q)=b (c q) • field c 1 q-a (c q) • field c Complex.I q := by
    dsimp only [a,b]
    rw [he q hq]
    exact tensor_units mu hc cover i k q hq
  dsimp only
  intro p hp
  have hmz : DifferentiableAt ℝ m (c p) :=
    ((hmu _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)
  have ha : DifferentiableAt ℝ a (c p) := Complex.reCLM.differentiableAt.comp (c p) hmz
  have hb : DifferentiableAt ℝ b (c p) := Complex.imCLM.differentiableAt.comp (c p) hmz
  obtain ⟨ht,K,hdiag,hxy⟩ := hprev p hp
  have h0 := (field_regular c (chart_mem i k) 1 p hp).mdifferentiableAt (by simp)
  have h1 := (field_regular c (chart_mem i k) Complex.I p hp).mdifferentiableAt (by simp)
  have hK := (hxy (field c 1) (field c Complex.I) h0 h1).2
  rw [field_bracket c (chart_mem i k) 1 Complex.I p hp,map_zero,add_zero] at hK
  have hcurl := LocalMaximalityChartCovariantDefect.coordinate_curl hreg c (chart_mem i k) R
    hgeom.1 hgeom.2.2.2.2.1 B a b hunits p hp (hgeom.2.1 (c p) (c.map_source hp)) ha hb
  have hpair := hK.symm.trans hcurl
  refine ⟨ht,K,hdiag,hxy,hpair,?_⟩
  intro V W
  have H := LocalMaximalityAlternatingFrame.frame_evaluation c (chart_mem i k) p hp K hdiag V W
  rw [hpair] at H
  exact H
end Bolza.LocalMaximalityCurveCovariantDefect
run_cmd do
  let n := ``Bolza.LocalMaximalityCurveCovariantDefect.coordinate_transport
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
