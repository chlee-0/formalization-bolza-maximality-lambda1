/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveCovariantDefect
public import Bolza.LocalMaximalityHolomorphicDefect
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveCodazzi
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
/-- Conditional actual Codazzi: holomorphicity of the literal quadratic coefficient
is an explicit geometric input. All real scalar/metric/tensor regularity is derived.
ONE already descended K is proved zero; the actual bracket correction is retained. -/
theorem holomorphic_transport
    (hhol : ∀ (i : Bool) (k : Kind), DifferentiableOn ℂ
      (fun z => (LocalMaximalityCurveRho.coordinate (g0 := g0) i k z : ℂ)*
        conj (LocalMaximalityCurveMu.chartValue mu i k z)) (chart i k).target) :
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
  ∀ p : Space,
    TensorialAt P Plane (fun Y => LocalMaximalityTensorDerivative.derivative B Y p) p ∧
    ∃ K : TangentSpace P p →L[ℝ] TangentSpace P p →L[ℝ] TangentSpace P p,
      (∀ V W,K V W=0) ∧
      ∀ (X Y : (q : Space) → TangentSpace P q),
        MDifferentiableAt P (P).tangent (fun q => (⟨q,X q⟩ : TangentBundle P Space)) p →
        MDifferentiableAt P (P).tangent (fun q => (⟨q,Y q⟩ : TangentBundle P Space)) p →
        K (X p) (Y p)=
          ThinPartConnectionTransport.connection Space (fun q => B q (Y q)) p (X p)-
          ThinPartConnectionTransport.connection Space (fun q => B q (X q)) p (Y p)-
          B p (ThinPartConnectionTransport.connection Space Y p (X p)-
            ThinPartConnectionTransport.connection Space X p (Y p)) ∧
        ThinPartConnectionTransport.connection Space (fun q => B q (Y q)) p (X p)-
          ThinPartConnectionTransport.connection Space (fun q => B q (X q)) p (Y p)=
          K (X p) (Y p)+B p (VectorField.mlieBracket P X Y p) ∧
        ThinPartConnectionTransport.connection Space (fun q => B q (Y q)) p (X p)-
          B p (ThinPartConnectionTransport.connection Space Y p (X p))=
          ThinPartConnectionTransport.connection Space (fun q => B q (X q)) p (Y p)-
          B p (ThinPartConnectionTransport.connection Space X p (Y p)) := by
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
  dsimp only
  intro p
  obtain ⟨i,k,hp⟩ := CurveAtlas.cover p
  let c := chart i k
  let R := LocalMaximalityCurveRho.coordinate (g0 := g0) i k
  let m := LocalMaximalityCurveMu.chartValue mu i k
  have hgeom := LocalMaximalityCurveChartConnection.coordinate_connection (g0 := g0)
    cover rho hr hbase Γ0 pr0 e0 ep0 sm0 hg0 i k
  have hmu := LocalMaximalityCurveMu.mu_smooth (g0 := g0) mu hc cover rho hr hbase phi hsmall
    Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh i k
  have hR : DifferentiableAt ℝ R (c p) :=
    ((hgeom.1 _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)
  have hm : DifferentiableAt ℝ m (c p) :=
    ((hmu _ (c.map_source hp)).contDiffAt (c.open_target.mem_nhds (c.map_source hp))).differentiableAt (by simp)
  have hf : DifferentiableAt ℂ (fun z => (R z : ℂ)*conj (m z)) (c p) :=
    (hhol i k).differentiableAt (c.open_target.mem_nhds (c.map_source hp))
  have hd := LocalMaximalityHolomorphicDefect.holomorphic_defect_zero R m (c p) hR hm
    (hgeom.2.1 (c p) (c.map_source hp)) hf
  obtain ⟨ht,K,hdiag,hxy,hpair,hframe⟩ :=
    LocalMaximalityCurveCovariantDefect.coordinate_transport (g0 := g0) mu hc cover rho hr hbase phi hsmall
      Γ0 Γh pr0 prh e0 eh ep0 eph sm0 smh hg0 hgh i k p hp
  have hz (V W : TangentSpace P p) : K V W=0 := by
    have H := hframe V W
    rw [hd.1,hd.2] at H
    simpa only [zero_smul,zero_add,smul_zero] using H
  refine ⟨ht,K,hz,?_⟩
  intro X Y hX hY
  have H := hxy X Y hX hY
  refine ⟨H.1,H.2,?_⟩
  have H0 := H.1
  rw [hz] at H0
  rw [map_sub] at H0
  apply sub_eq_zero.mp
  calc
    _ = (ThinPartConnectionTransport.connection Space (fun q => B q (Y q)) p (X p)-
        ThinPartConnectionTransport.connection Space (fun q => B q (X q)) p (Y p))-
        (B p (ThinPartConnectionTransport.connection Space Y p (X p))-
          B p (ThinPartConnectionTransport.connection Space X p (Y p))) := by abel
    _ = 0 := H0.symm
end Bolza.LocalMaximalityCurveCodazzi
run_cmd do
  let n := ``Bolza.LocalMaximalityCurveCodazzi.holomorphic_transport
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
