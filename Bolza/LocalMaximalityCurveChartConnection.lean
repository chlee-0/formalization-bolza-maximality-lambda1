/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveRho
public import Bolza.LocalMaximalityChartKoszul
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveChartConnection
open Topology Set Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
open LocalMaximalityChartFields
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
/-- One actual baseline cover derives the chart fields, metric and installed connection coefficients.
No desired frame, pairing, regularity, bracket or connection law is supplied. -/
theorem coordinate_connection (cover : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (pr : ℍ → Space) (e : Ambient Γ ≃ₜ Space)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z)
    (sm : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace C z),g0.g.inner (pr z)
      (mfderiv C C pr z v) (mfderiv C C pr z w)=
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
    (i : Bool) (k : Kind) :
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm
      (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr sm hg)
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ pr e ep)
    letI : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
      IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤ω by simp)
    let c := chart i k
    let R := LocalMaximalityCurveRho.coordinate (g0 := g0) i k
    ContDiffOn ℝ ∞ R c.target ∧ (∀ z∈c.target,0<R z) ∧
      (∀ p∈c.source,∀ v : ℂ,ContMDiffAt P (P).tangent ∞
        (fun q => (⟨q,field c v q⟩ : TangentBundle P Space)) p) ∧
      (∀ p∈c.source,∀ v w : ℂ,VectorField.mlieBracket P (field c v) (field c w) p=0) ∧
      (∀ p∈c.source,∀ v w : ℂ,inner ℝ (field c v p) (field c w p)=R (c p)*inner ℝ v w) ∧
      (∀ p∈c.source,∀ u v : ℂ,
        let d := fderiv ℝ R (c p)
        ThinPartConnectionTransport.connection Space (field c v) p (field c u p)=
          ((d u*v.re+d v*u.re-d 1*inner ℝ u v)/(2*R (c p))) • field c 1 p+
          ((d u*v.im+d v*u.im-d Complex.I*inner ℝ u v)/(2*R (c p))) • field c Complex.I p) ∧
      (∀ p∈c.source,
        let E0 := field c 1
        let E1 := field c Complex.I
        let a := fderiv ℝ R (c p) 1/(2*R (c p))
        let b := fderiv ℝ R (c p) Complex.I/(2*R (c p))
        ThinPartConnectionTransport.connection Space E0 p (E0 p)=a • E0 p-b • E1 p ∧
        ThinPartConnectionTransport.connection Space E1 p (E0 p)=b • E0 p+a • E1 p ∧
        ThinPartConnectionTransport.connection Space E0 p (E1 p)=b • E0 p+a • E1 p ∧
        ThinPartConnectionTransport.connection Space E1 p (E1 p)=(-a) • E0 p+b • E1 p) ∧
      (∀ p∈c.source,∀ u v : ℂ,ContMDiffAt P (P).tangent ∞ (fun q => (⟨q,
        ThinPartConnectionTransport.connection Space (field c v) q (field c u q)⟩ :
          TangentBundle P Space)) p) := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g0)
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm
    (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr sm hg)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ pr e ep)
  let hreg : IsContMDiffRiemannianBundle P 1 Plane (fun p : Space => TangentSpace P p) :=
    IsContMDiffRiemannianBundle.of_le (show (1 : ℕ∞ω)≤ω by simp)
  letI := hreg
  let c := chart i k
  let R := LocalMaximalityCurveRho.coordinate (g0 := g0) i k
  have hR := LocalMaximalityCurveRho.smooth_positive (g0 := g0) cover rho hr hbase Γ pr e ep sm hg i k
  have hval (p : Space) (hp : p∈c.source) : R (c p)=rho i k ⟨p,hp⟩ := by
    have H := LocalMaximalityCurveRho.coordinate_eq cover rho hr hbase i k (c p) (c.map_source hp)
    change R (c p)=rho i k ⟨c.symm (c p),c.map_target (c.map_source hp)⟩ at H
    simpa only [c.left_inv hp] using H
  have hM (p : Space) (hp : p∈c.source) (v w : ℂ) :
      inner ℝ (field c v p) (field c w p)=R (c p)*inner ℝ v w := by
    change g0.g.inner p (LocalMaximalityModelMetric.tangentEquiv p (field c v p))
      (LocalMaximalityModelMetric.tangentEquiv p (field c w p))=_
    rw [hbase,FrameChange.assembledMetric_in_chart cover rho hr i k p hp,
      LocalConformalFrame.metric_apply]
    have hx (a : ℂ) : LocalConformalFrame.coordinates i k p hp
        (LocalMaximalityModelMetric.tangentEquiv p (field c a p))=a := by
      rw [field_model c (chart_mem i k) a p hp]
      exact (LocalConformalFrame.coordinates i k p hp).apply_symm_apply a
    rw [hx,hx,hval p hp]
  refine ⟨hR.1,hR.2.1,?_,?_,hM,?_,?_,?_⟩
  · intro p hp v
    exact field_regular c (chart_mem i k) v p hp
  · intro p hp v w
    exact field_bracket c (chart_mem i k) v w p hp
  · intro p hp u v
    exact LocalMaximalityChartKoszul.connection_coordinates hreg c (chart_mem i k) R hR.1 hM
      p hp (hR.2.1 (c p) (c.map_source hp)) u v
  · intro p hp
    exact LocalMaximalityChartKoszul.unit_connection hreg c (chart_mem i k) R hR.1 hM
      p hp (hR.2.1 (c p) (c.map_source hp))
  · intro p hp u v
    exact LocalMaximalityChartKoszul.connection_regular hreg c (chart_mem i k) R hR.1 hM
      hR.2.1 p hp u v
end Bolza.LocalMaximalityCurveChartConnection
run_cmd do
  let n := ``Bolza.LocalMaximalityCurveChartConnection.coordinate_connection
  let i ← Lean.getConstInfo n
  if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
  if let some e := i.value? then
    if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
