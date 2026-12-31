/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.LocalMaximalityCurveRho
public import Bolza.LocalMaximalityCurvePhi
public import Bolza.LocalMaximalityBeltramiRecovery
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 32768
set_option backward.isDefEq.respectTransparency false
namespace Bolza.LocalMaximalityCurveMu
attribute [local irreducible] LocalMaximalityCurveMetric.bundle
open Topology Set Bundle Complex
open scoped Manifold ContDiff UpperHalfPlane ComplexConjugate
open GluedCurve CurveAtlas ThinPartFermi ThinPartEmbeddedCollar ThinPartAmbientCharts
local notation "P" => 𝓘(ℝ,Plane)
local notation "C" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)
/-- The actual inverse chart derivative is the existing coordinate equivalence inverse. -/
theorem inverse_vector (i : Bool) (k : Kind) (z : ℂ) (hz : z ∈ (chart i k).target) (v : ℂ) :
    mfderiv C C (chart i k).symm z v =
      (LocalConformalFrame.coordinates i k ((chart i k).symm z) ((chart i k).map_target hz)).symm v := by
  change mfderiv C C (chart i k).symm z v =
    mfderiv C C (chart i k).symm ((chart i k) ((chart i k).symm z)) v
  rw [(chart i k).right_inv hz]

/-- A single actual cover derives smoothness of every actual complex chart Gram entry. -/
theorem gram_smooth (g : RiemannianBundle (fun p : Space => TangentSpace C p))
    (Γ : Subgroup (ℍ ≃ᵢ ℍ)) (pr : ℍ → Space) (e : Ambient Γ ≃ₜ Space)
    (ep : ∀ z,e (ambientProjection Γ z)=pr z)
    (sm : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph C P ω pr)
    (hg : ∀ (z : ℍ) (v w : TangentSpace C z),g.g.inner (pr z)
      (mfderiv C C pr z v) (mfderiv C C pr z w)=
        upperMetric z (ThinPartFermiCovering.realTangent z v) (ThinPartFermiCovering.realTangent z w))
    (i : Bool) (k : Kind) (a b : Fin 2) :
    ContDiffOn ℝ ∞ (fun z => LocalMaximalityCurveVolume.gram g (chart i k).symm z a b)
      (chart i k).target := by
  letI := LocalMaximalityCurveModelVolume.baseMetric
  letI := ThinPartRealModel.chartedSpace Space
  letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
  letI := LocalMaximalityModelMetric.bundle (gC := g)
  letI := ThinPartSourceMetricRegularity.source_analytic_bundle pr sm
    (LocalMaximalityCurveDensityRegularity.cover_isometry g pr sm hg)
    (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ pr e ep)
  have hf : ContMDiffOn C P ω (chart i k).symm (chart i k).target := by
    intro z hz
    exact (ThinPartRealModel.identity_to_real.contMDiffAt.comp z
      (contMDiffAt_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas (I := C) (n := ω) (chart_mem i k)) hz)).contMDiffWithinAt
  have H := LocalMaximalityModelGram.gram_smooth (chart i k).symm (chart i k).target
    (chart i k).open_target hf (Complex.orthonormalBasisOneI a) (Complex.orthonormalBasisOneI b)
  apply H.congr
  intro z hz
  symm
  change g.g.inner ((chart i k).symm z)
    (LocalMaximalityModelMetric.tangentEquiv _ (mfderiv C P (chart i k).symm z (Complex.orthonormalBasisOneI a)))
    (LocalMaximalityModelMetric.tangentEquiv _ (mfderiv C P (chart i k).symm z (Complex.orthonormalBasisOneI b))) = _
  simpa only [LocalMaximalityCurveVolume.gram,
    LocalMaximalityModelGram.derivative (chart i k).symm z
    (contMDiffAt_symm_of_mem_maximalAtlas
      (IsManifold.subset_maximalAtlas (I := C) (n := ω) (chart_mem i k)) hz)]

/-- A total scalar function whose restriction is the literal local chart coefficient.
No continuity across the boundary or across selected cells is asserted. -/
def chartValue (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (i : Bool) (k : Kind) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ (chart i k).target then mu i k ⟨(chart i k).symm z,(chart i k).map_target hz⟩ else 0

variable [g0 : RiemannianBundle (fun p : Space => TangentSpace C p)]
  (mu : ∀ i k,FrameRegularity.Patch i k → ℂ) (hc : BeltramiEnergy.Compatible mu)
  (cover : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k → ℝ)
  (hr : FrameChange.Compatible rho)
  (hbase : ∀ p (v w : TangentSpace C p),g0.g.inner p v w=FrameChange.assembledMetric cover rho p v w)
  (phi : Space → ℝ) (hsmall : ∀ p,‖BeltramiEnergy.selected cover mu p‖<1)
local notation "gH" => LocalMaximalityCurveMetric.bundle (g0 := g0) mu hc cover phi hsmall
include hc hr hbase hsmall in
/-- Actual mixed target Gram entries recover the literal coefficient, including mu=0. -/
theorem recovery_value (i : Bool) (k : Kind) (z : ℂ) (hz : z ∈ (chart i k).target) :
    let H := LocalMaximalityCurveVolume.gram gH (chart i k).symm z
    let t := LocalMaximalityCurveMetric.weight phi ((chart i k).symm z)*
      LocalMaximalityCurveRho.coordinate (g0 := g0) i k z
    (((H 0 0-H 1 1 : ℝ) : ℂ)+((2*H 0 1 : ℝ) : ℂ)*I)/((4*t : ℝ) : ℂ)=chartValue mu i k z := by
  let p : FrameRegularity.Patch i k := ⟨(chart i k).symm z,(chart i k).map_target hz⟩
  have hG (a b : Fin 2) : LocalMaximalityCurveVolume.gram gH (chart i k).symm z a b=
      LocalMaximalityCurveMetric.weight phi p.val*rho i k p*
        inner ℝ (Complex.orthonormalBasisOneI a+mu i k p*conj (Complex.orthonormalBasisOneI a))
          (Complex.orthonormalBasisOneI b+mu i k p*conj (Complex.orthonormalBasisOneI b)) := by
    unfold LocalMaximalityCurveVolume.gram
    simp only [inverse_vector i k z hz]
    change (letI := gH; inner ℝ
      ((LocalConformalFrame.coordinates i k p.val p.property).symm (Complex.orthonormalBasisOneI a))
      ((LocalConformalFrame.coordinates i k p.val p.property).symm (Complex.orthonormalBasisOneI b)))=_
    rw [LocalMaximalityCurveMetric.chart_inner (g0 := g0) mu hc cover rho hr hbase phi hsmall
      i k p.val p.property]
    simp only [ContinuousLinearEquiv.apply_symm_apply]
  dsimp only
  rw [hG 0 0,hG 1 1,hG 0 1,LocalMaximalityCurveRho.coordinate_eq cover rho hr hbase i k z hz]
  simp only [Complex.coe_orthonormalBasisOneI,Matrix.cons_val_zero,Matrix.cons_val_one,
    chartValue,dif_pos hz]
  exact LocalMaximalityBeltramiRecovery.recovery (mu i k p)
    (LocalMaximalityCurveMetric.weight phi p.val*rho i k p)
    (mul_ne_zero (Real.exp_ne_zero _) (LocalMaximalityCurveCoefficient.rho_pos cover rho hr hbase i k p).ne')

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
/-- Two actual metric covers derive spatial regularity of the literal mu.
Neither mu regularity nor harmonicity is supplied or concluded as a correctness premise. -/
theorem mu_smooth (i : Bool) (k : Kind) :
    ContDiffOn ℝ ∞ (chartValue mu i k) (chart i k).target := by
  have hp : ContDiffOn ℝ ∞ (fun z => phi ((chart i k).symm z)) (chart i k).target := by
    letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    letI : IsManifold P ω Space := ThinPartRealModel.analytic_manifold
    have h := LocalMaximalityCurvePhi.phi_smooth (g0 := g0) mu hc cover rho hr hbase phi hsmall
      pr0 prh sm0 smh hg0 hgh
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γ0 pr0 e0 ep0)
      (LocalMaximalityCurveDensityTransport.sourceCover_surjective Γh prh eh eph)
    intro z hz
    have hf : ContMDiffAt C P ∞ (chart i k).symm z :=
      (ThinPartRealModel.identity_to_real.contMDiffAt.comp z
        (contMDiffAt_symm_of_mem_maximalAtlas
          (IsManifold.subset_maximalAtlas (I := C) (n := ω) (chart_mem i k)) hz)).of_le (by simp)
    exact ((h _).comp z hf).contDiffAt.contDiffWithinAt
  have hR := LocalMaximalityCurveRho.smooth_positive (g0 := g0) cover rho hr hbase
    Γ0 pr0 e0 ep0 sm0 hg0 i k
  have hH (a b : Fin 2) := gram_smooth gH Γh prh eh eph smh hgh i k a b
  have ht : ContDiffOn ℝ ∞ (fun z => LocalMaximalityCurveMetric.weight phi ((chart i k).symm z)*
      LocalMaximalityCurveRho.coordinate (g0 := g0) i k z) (chart i k).target :=
    ((contDiffOn_const.mul hp).exp).mul hR.1
  have H := LocalMaximalityBeltramiRecovery.recovery_smooth _ _ _ _
    (hH 0 0) (hH 1 1) (hH 0 1) ht
    (fun z hz => mul_ne_zero (Real.exp_ne_zero _) (hR.2.1 z hz).ne')
  apply H.congr
  intro z hz
  exact (recovery_value (g0 := g0) mu hc cover rho hr hbase phi hsmall i k z hz).symm
end Bolza.LocalMaximalityCurveMu
run_cmd do
  for n in [``Bolza.LocalMaximalityCurveMu.inverse_vector, ``Bolza.LocalMaximalityCurveMu.gram_smooth,
      ``Bolza.LocalMaximalityCurveMu.chartValue, ``Bolza.LocalMaximalityCurveMu.recovery_value,
      ``Bolza.LocalMaximalityCurveMu.mu_smooth] do
    let i ← Lean.getConstInfo n
    if i.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some e := i.value? then
      if e.hasSorry then Lean.throwError m!"{n}: recovery in body"
