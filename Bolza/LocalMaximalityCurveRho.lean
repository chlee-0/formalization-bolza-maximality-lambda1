/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityModelGram
public import Bolza.LocalMaximalityCurveDensityTransport
public import Bolza.LocalMaximalityCurveCoefficient
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveRho
open Topology Set Bundle
open scoped Manifold ContDiff UpperHalfPlane
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
/-- Actual coordinate Gram entry on the open chart target, with no regularity assumed. -/
def coordinate (i : Bool) (k : Kind) (z : ℂ) : ℝ :=
  g0.g.inner ((chart i k).symm z)
    (mfderiv C C (chart i k).symm z (1:ℂ)) (mfderiv C C (chart i k).symm z (1:ℂ))

/-- On its genuine chart target this is the literal compatible metric density. -/
theorem coordinate_eq (cover : MeasurableFrame.Cover)
    (rho : ∀ i k,FrameRegularity.Patch i k → ℝ) (hr : FrameChange.Compatible rho)
    (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
    (i : Bool) (k : Kind) (z : ℂ) (hz : z ∈ (chart i k).target) :
    coordinate (g0 := g0) i k z = rho i k ⟨(chart i k).symm z,(chart i k).map_target hz⟩ := by
  have hv : LocalConformalFrame.frame i k ((chart i k).symm z)
      ((chart i k).map_target hz) 1 0 = mfderiv C C (chart i k).symm z (1:ℂ) := by
    change mfderiv C C (chart i k).symm ((chart i k) ((chart i k).symm z))
      ((1 / Real.sqrt (1:ℝ) : ℝ) • Complex.orthonormalBasisOneI 0) = _
    rw [(chart i k).right_inv hz]
    simp [Complex.coe_orthonormalBasisOneI]
  unfold coordinate
  rw [LocalMaximalityCurveCoefficient.rho_unit cover rho hr hbase,hv]

/-- A single actual analytic-isometric baseline cover derives smooth positive
rho and its square root in each genuine complex chart. No target metric is used. -/
theorem smooth_positive (cover : MeasurableFrame.Cover)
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
    ContDiffOn ℝ ∞ (coordinate (g0 := g0) i k) (chart i k).target ∧
    (∀ z ∈ (chart i k).target,0<coordinate (g0 := g0) i k z) ∧
    ContDiffOn ℝ ∞ (fun z => Real.sqrt (coordinate (g0 := g0) i k z)) (chart i k).target := by
  have H : letI := ThinPartRealModel.chartedSpace Space
      letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
      letI := LocalMaximalityModelMetric.bundle (gC := g0)
      IsContMDiffRiemannianBundle P ω Plane (fun p : Space => TangentSpace P p) := by
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    exact ThinPartSourceMetricRegularity.source_analytic_bundle pr sm
      (LocalMaximalityCurveDensityRegularity.cover_isometry g0 pr sm hg)
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ pr e ep)
  have hs : ContDiffOn ℝ ∞ (coordinate (g0 := g0) i k) (chart i k).target := by
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    letI := LocalMaximalityModelMetric.bundle (gC := g0)
    letI := H
    have hf : ContMDiffOn C P ω (chart i k).symm (chart i k).target := by
      intro z hz
      exact (ThinPartRealModel.identity_to_real.contMDiffAt.comp z
        (contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (I := C) (n := ω) (chart_mem i k)) hz)).contMDiffWithinAt
    have HG := LocalMaximalityModelGram.gram_smooth (chart i k).symm (chart i k).target
      (chart i k).open_target hf 1 1
    apply HG.congr
    intro z hz
    symm
    change g0.g.inner ((chart i k).symm z)
      (LocalMaximalityModelMetric.tangentEquiv _ (mfderiv C P (chart i k).symm z (1:ℂ)))
      (LocalMaximalityModelMetric.tangentEquiv _ (mfderiv C P (chart i k).symm z (1:ℂ))) = _
    rw [LocalMaximalityModelGram.derivative (chart i k).symm z
      (contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (I := C) (n := ω) (chart_mem i k)) hz)]
    rfl
  have hp (z : ℂ) (hz : z ∈ (chart i k).target) : 0<coordinate (g0 := g0) i k z := by
    rw [coordinate_eq cover rho hr hbase i k z hz]
    exact LocalMaximalityCurveCoefficient.rho_pos cover rho hr hbase i k _
  exact ⟨hs,hp,hs.sqrt (fun z hz => (hp z hz).ne')⟩
end Bolza.LocalMaximalityCurveRho
run_cmd do
  for n in [``Bolza.LocalMaximalityCurveRho.coordinate, ``Bolza.LocalMaximalityCurveRho.coordinate_eq,
      ``Bolza.LocalMaximalityCurveRho.smooth_positive] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
