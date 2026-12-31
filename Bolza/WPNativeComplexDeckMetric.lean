/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.WPNativeComplexDeckAction
public import Bolza.ThinPartAmbientMetric
public import Mathlib.Analysis.Calculus.ContDiff.Operations
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
namespace Bolza.WPNativeComplexDeckMetric
open Complex Set Topology Filter Bundle
open scoped Manifold ContDiff ComplexConjugate UpperHalfPlane
open GluedCurve CurveAtlas LocalConformalFrame
open WPNativeCoverOrientation WPNativeComplexDeckAction
local notation "Ir" => 𝓘(ℝ,ℂ)
local notation "P" => 𝓘(ℝ,ThinPartFermi.Plane)
local notation "CC" => 𝓘(ℂ,ℂ)
section Generic
variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y]
theorem real_contMDiffAt (f : X→Y) (x : X) (hf : ContMDiffAt CC CC ω f x) :
    ContMDiffAt Ir Ir ω f x := by
  rw [contMDiffAt_iff] at hf ⊢
  refine ⟨hf.1,?_⟩
  simpa [extChartAt] using hf.2.restrict_scalars ℝ

theorem real_contMDiff (f : X→Y) (hf : ContMDiff CC CC ω f) :
    ContMDiff Ir Ir ω f := fun x=>real_contMDiffAt f x (hf x)
end Generic

section Native
variable (pr0 : ℍ→Space)
  (sm0 : letI := LocalMaximalityCurveModelVolume.baseMetric
    letI := ThinPartRealModel.chartedSpace Space
    IsLocalDiffeomorph Ir P ω pr0)
  (Γ0 : Subgroup (ℍ ≃ᵢ ℍ))
  (e0 : ThinPartEmbeddedCollar.Ambient Γ0 ≃ₜ Space)
  (ep0 : ∀ z,e0 (ThinPartEmbeddedCollar.ambientProjection Γ0 z)=pr0 z)

variable (C : MeasurableFrame.Cover) (rho : ∀ i k,FrameRegularity.Patch i k→ℝ)
  (hr : FrameChange.Compatible rho) (hpos : ∀ i k p,0<rho i k p)
  (g0 : RiemannianBundle (fun p : Space=>TangentSpace Ir p))
  (hbase : ∀ p v w,g0.g.inner p v w=FrameChange.assembledMetric C rho p v w)
  (hg0 : ∀ (z : ℍ) (v w : TangentSpace Ir z),g0.g.inner (pr0 z)
    (mfderiv Ir Ir pr0 z v) (mfderiv Ir Ir pr0 z w)=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z w))
  (zbase : ℍ) (hpositive : globalSign pr0 zbase=1)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_deck_realAt (g : Γ0) (z : ℍ) : ContMDiffAt Ir Ir ω (g : ℍ≃ᵢℍ) z :=
  real_contMDiffAt _ z (actual_deck_analyticAt pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g z)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_deck_real (g : Γ0) : ContMDiff Ir Ir ω (g : ℍ≃ᵢℍ) :=
  real_contMDiff _ (actual_deck_analytic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_inverse_deck_real (g : Γ0) : ContMDiff Ir Ir ω (g : ℍ≃ᵢℍ).symm :=
  real_contMDiff _ (actual_inverse_deck_analytic pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g)

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_analyticAction : ThinPartAmbientCharts.AnalyticAction Γ0 :=
  fun g=>actual_deck_real pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g

include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_deck_metric (g : Γ0) (z : ℍ) (v u : TangentSpace Ir z) :
    ThinPartFermi.upperMetric ((g : ℍ≃ᵢℍ) z)
      (ThinPartFermiCovering.realTangent ((g : ℍ≃ᵢℍ) z) (mfderiv Ir Ir (g : ℍ≃ᵢℍ) z v))
      (ThinPartFermiCovering.realTangent ((g : ℍ≃ᵢℍ) z) (mfderiv Ir Ir (g : ℍ≃ᵢℍ) z u))=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z u) :=
  ThinPartAmbientMetric.isometry_metric (g : ℍ≃ᵢℍ)
    ((actual_deck_real pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive g).of_le (by simp)) z v u

variable (h0 : ThinPartAmbientCharts.LocalDisjoint Γ0)
include sm0 ep0 hr hpos hbase hg0 hpositive in
theorem actual_quotient_metric (z : ℍ) (v u : TangentSpace Ir z) :
    letI := ThinPartAmbientCharts.chartedSpace Γ0 h0
    ThinPartAmbientMetric.metricMap Γ0 h0 (actual_analyticAction pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive)
      (ThinPartEmbeddedCollar.ambientProjection Γ0 z)
      (mfderiv Ir P (ThinPartEmbeddedCollar.ambientProjection Γ0) z v)
      (mfderiv Ir P (ThinPartEmbeddedCollar.ambientProjection Γ0) z u)=
    ThinPartFermi.upperMetric z (ThinPartFermiCovering.realTangent z v)
      (ThinPartFermiCovering.realTangent z u) :=
  ThinPartAmbientMetric.metric_projection Γ0 h0 (actual_analyticAction pr0 sm0 Γ0 e0 ep0 C rho hr hpos g0 hbase hg0 zbase hpositive) z v u
end Native
end Bolza.WPNativeComplexDeckMetric

run_cmd do
  for n in [
      ``Bolza.WPNativeComplexDeckMetric.real_contMDiffAt,
      ``Bolza.WPNativeComplexDeckMetric.real_contMDiff,
      ``Bolza.WPNativeComplexDeckMetric.actual_deck_realAt,
      ``Bolza.WPNativeComplexDeckMetric.actual_deck_real,
      ``Bolza.WPNativeComplexDeckMetric.actual_inverse_deck_real,
      ``Bolza.WPNativeComplexDeckMetric.actual_analyticAction,
      ``Bolza.WPNativeComplexDeckMetric.actual_deck_metric,
      ``Bolza.WPNativeComplexDeckMetric.actual_quotient_metric] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print Bolza.WPNativeComplexDeckMetric.real_contMDiffAt
#print axioms Bolza.WPNativeComplexDeckMetric.real_contMDiffAt
#print Bolza.WPNativeComplexDeckMetric.real_contMDiff
#print axioms Bolza.WPNativeComplexDeckMetric.real_contMDiff
#print Bolza.WPNativeComplexDeckMetric.actual_deck_realAt
#print axioms Bolza.WPNativeComplexDeckMetric.actual_deck_realAt
#print Bolza.WPNativeComplexDeckMetric.actual_deck_real
#print axioms Bolza.WPNativeComplexDeckMetric.actual_deck_real
#print Bolza.WPNativeComplexDeckMetric.actual_inverse_deck_real
#print axioms Bolza.WPNativeComplexDeckMetric.actual_inverse_deck_real
#print Bolza.WPNativeComplexDeckMetric.actual_analyticAction
#print axioms Bolza.WPNativeComplexDeckMetric.actual_analyticAction
#print Bolza.WPNativeComplexDeckMetric.actual_deck_metric
#print axioms Bolza.WPNativeComplexDeckMetric.actual_deck_metric
#print Bolza.WPNativeComplexDeckMetric.actual_quotient_metric
#print axioms Bolza.WPNativeComplexDeckMetric.actual_quotient_metric
