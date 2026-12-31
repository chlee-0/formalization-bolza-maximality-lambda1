/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0ComplexRegularBundle
public import Bolza.H0ComplexContinuous
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.Algebra.SMul
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0PrimitiveGlobalRegularity
open Bundle Topology
open scoped Bundle ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexRegularBundle H0ComplexTangentCoordinates
open H0QuadraticSectionsPrepared
local notation "Ic" => 𝓘(ℂ, ℂ)

/-- Whole global coordinates reduce to the actual primitive scalar coefficient. -/
theorem global_model (Q : QuadraticSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    ((tensorTriv i k) (TotalSpace.mk' TensorModel p
      (H0ComplexContinuous.globalTensor Q p))).2 =
      eval Q i k (chart i k p) • modelProduct := by
  calc
    _ = (H0ComplexContinuous.globalTensor Q p
        ((H0ComplexChartTensors.coordinates i k p hp).symm 1)
        ((H0ComplexChartTensors.coordinates i k p hp).symm 1)) • modelProduct := by
      simpa only [tangentTriv_inverse i k p hp 1] using
        tensorTriv_coordinate_eq i k p hp (H0ComplexContinuous.globalTensor Q p)
    _ = _ := by
      rw [H0ComplexContinuous.globalTensor_eq_localTensor Q i k p hp,
        H0ComplexContinuous.localTensor_recover Q i k p hp]

/-- Cauchy regularity is used only on the actual open parameter target. -/
theorem coefficient_regular_on (Q : QuadraticSection) (i : Bool) (k : Kind) :
    ContMDiffOn Ic Ic ω (fun p : Space => eval Q i k (chart i k p))
      (chart i k).source := by
  have hq : ContDiffOn ℂ ω (eval Q i k) (parameters k) :=
    (Q.holomorphic i k).contDiffOn (parameters k).isOpen
  have hc : ContMDiffOn Ic Ic ω (chart i k) (chart i k).source :=
    contMDiffOn_of_mem_maximalAtlas (I := Ic) (n := ω)
      (StructureGroupoid.subset_maximalAtlas _ (chart_mem i k))
  apply hq.contMDiffOn.comp hc
  intro p hp
  have ht := (chart i k).map_source hp
  change (chart i k) p ∈ (parameters k : Set ℂ)
  simpa only [chart_target] using ht

/-- Actual local model coordinates give base-point analytic global section regularity. -/
theorem globalTensor_regular (Q : QuadraticSection) :
    ContMDiff Ic ((Ic).prod 𝓘(ℂ, TensorModel)) ω
      (fun p : Space => TotalSpace.mk' TensorModel p (H0ComplexContinuous.globalTensor Q p)) := by
  letI cotTop : ∀ x : Space, IsTopologicalAddGroup (TangentSpace Ic x →L[ℂ] ℂ) :=
    fun x => ContinuousLinearMap.isTopologicalAddGroup
      (E := TangentSpace Ic x) (F := ℂ) (σ := RingHom.id ℂ)
  letI cotAdd : ∀ x : Space, ContinuousAdd (TangentSpace Ic x →L[ℂ] ℂ) :=
    fun x => (cotTop x).toContinuousAdd
  letI tensorTop : ∀ x : Space, IsTopologicalAddGroup (TensorFiber x) :=
    fun x => ContinuousLinearMap.isTopologicalAddGroup
      (E := TangentSpace Ic x) (F := TangentSpace Ic x →L[ℂ] ℂ) (σ := RingHom.id ℂ)
  letI tensorAdd : ∀ x : Space, ContinuousAdd (TensorFiber x) :=
    fun x => (tensorTop x).toContinuousAdd
  letI tensorModule : ∀ x : Space, Module ℂ (TensorFiber x) :=
    fun x => ContinuousLinearMap.module
  letI tensorReg : ContMDiffVectorBundle ω TensorModel (TensorFiber : Space → Type) Ic := tensor_regular
  intro p
  obtain ⟨i,k,hp⟩ := cover p
  have hb : p ∈ (tensorTriv i k).baseSet := by
    rw [tensorTriv_baseSet]
    exact hp
  apply (Bundle.Trivialization.contMDiffAt_section_iff
    (IB := Ic) (F := TensorModel) (E := TensorFiber) (n := ω)
    (s := H0ComplexContinuous.globalTensor Q) (tensorTriv i k) hb).mpr
  have hs := (coefficient_regular_on Q i k p hp).contMDiffAt
    ((chart i k).open_source.mem_nhds hp)
  let modelLinear : ℂ →L[ℂ] TensorModel :=
    (ContinuousLinearMap.id ℂ ℂ).smulRight modelProduct
  have hmodelLinear : ContMDiff Ic 𝓘(ℂ, TensorModel) ω modelLinear :=
    ContinuousLinearMap.contMDiff (𝕜 := ℂ) (E := ℂ) (F := TensorModel) (n := ω) modelLinear
  have hm : ContMDiffAt Ic 𝓘(ℂ, TensorModel) ω
      (fun y : Space => eval Q i k (chart i k y) • modelProduct) p := by
    simpa only [Function.comp_def, modelLinear, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.id_apply] using hmodelLinear.contMDiffAt.comp p hs
  apply hm.congr_of_eventuallyEq
  filter_upwards [(chart i k).open_source.mem_nhds hp] with y hy
  exact global_model Q i k y hy

/-- The faithful forward map lands in ALL actual analytic dependent sections. -/
def toRegularSection (Q : QuadraticSection) : RegularTensorSection :=
  ⟨H0ComplexContinuous.globalTensor Q,globalTensor_regular Q⟩

theorem toRegularSection_injective : Function.Injective toRegularSection := by
  intro Q R h
  apply H0ComplexContinuous.globalTensor_injective
  exact congrArg (fun s : RegularTensorSection => (s : ∀ p : Space,TensorFiber p)) h

/-- Nonzero actual global q2 transfers to the proposed bundled forward map. -/
theorem toRegularSection_infinity :
    toRegularSection (standard 2) infinity
      ((tangentTriv true .zero).symmL ℂ infinity 1)
      ((tangentTriv true .zero).symmL ℂ infinity 1)=4 := by
  change H0ComplexContinuous.globalTensor (standard 2) infinity
      ((tangentTriv true .zero).symmL ℂ infinity 1)
      ((tangentTriv true .zero).symmL ℂ infinity 1)=4
  rw [tangentTriv_inverse true .zero infinity infinity_chart 1]
  exact H0ComplexContinuous.infinity_model
end Bolza.H0PrimitiveGlobalRegularity

run_cmd do
  for n in [
      ``Bolza.H0PrimitiveGlobalRegularity.global_model,
      ``Bolza.H0PrimitiveGlobalRegularity.coefficient_regular_on,
      ``Bolza.H0PrimitiveGlobalRegularity.globalTensor_regular,
      ``Bolza.H0PrimitiveGlobalRegularity.toRegularSection,
      ``Bolza.H0PrimitiveGlobalRegularity.toRegularSection_injective,
      ``Bolza.H0PrimitiveGlobalRegularity.toRegularSection_infinity,
      ``Bolza.H0ComplexRegularBundle.tensorTriv_coordinate_eq,
      ``Bolza.H0ComplexRegularBundle.tensorTriv_baseSet,
      ``Bolza.H0ComplexRegularBundle.tensor_regular,
      ``Bolza.H0ComplexRegularBundle.RegularTensorSection,
      ``Bolza.H0ComplexRegularBundle.modelProduct,
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv_inverse,
      ``Bolza.CurveAtlas.cover,
      ``Bolza.CurveAtlas.chart_mem,
      ``Bolza.CurveAtlas.chart_target,
      ``Bolza.H0ComplexContinuous.globalTensor,
      ``Bolza.H0ComplexContinuous.globalTensor_eq_localTensor,
      ``Bolza.H0ComplexContinuous.localTensor_recover,
      ``Bolza.H0ComplexContinuous.globalTensor_injective,
      ``Bolza.H0ComplexContinuous.infinity_model,
      ``DifferentiableOn.contDiffOn,
      ``contMDiffOn_of_mem_maximalAtlas,
      ``Bundle.Trivialization.contMDiffAt_section_iff,
      ``ContMDiffAt.congr_of_eventuallyEq,
      ``ContMDiffWithinAt.contMDiffAt] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0PrimitiveGlobalRegularity.global_model
#print axioms Bolza.H0PrimitiveGlobalRegularity.global_model

#print Bolza.H0PrimitiveGlobalRegularity.coefficient_regular_on
#print axioms Bolza.H0PrimitiveGlobalRegularity.coefficient_regular_on

#print Bolza.H0PrimitiveGlobalRegularity.globalTensor_regular
#print axioms Bolza.H0PrimitiveGlobalRegularity.globalTensor_regular

#print Bolza.H0PrimitiveGlobalRegularity.toRegularSection
#print axioms Bolza.H0PrimitiveGlobalRegularity.toRegularSection

#print Bolza.H0PrimitiveGlobalRegularity.toRegularSection_injective
#print axioms Bolza.H0PrimitiveGlobalRegularity.toRegularSection_injective

#print Bolza.H0PrimitiveGlobalRegularity.toRegularSection_infinity
#print axioms Bolza.H0PrimitiveGlobalRegularity.toRegularSection_infinity

#print Bolza.H0ComplexRegularBundle.tensorTriv_coordinate_eq
#print axioms Bolza.H0ComplexRegularBundle.tensorTriv_coordinate_eq

#print Bolza.H0ComplexRegularBundle.tensorTriv_baseSet
#print axioms Bolza.H0ComplexRegularBundle.tensorTriv_baseSet

#print Bolza.H0ComplexRegularBundle.tensor_regular
#print axioms Bolza.H0ComplexRegularBundle.tensor_regular

#print Bolza.H0ComplexRegularBundle.RegularTensorSection
#print axioms Bolza.H0ComplexRegularBundle.RegularTensorSection

#print Bolza.H0ComplexRegularBundle.modelProduct
#print axioms Bolza.H0ComplexRegularBundle.modelProduct

#print Bolza.H0ComplexTangentCoordinates.tangentTriv_inverse
#print axioms Bolza.H0ComplexTangentCoordinates.tangentTriv_inverse

#print Bolza.CurveAtlas.cover
#print axioms Bolza.CurveAtlas.cover

#print Bolza.CurveAtlas.chart_mem
#print axioms Bolza.CurveAtlas.chart_mem

#print Bolza.CurveAtlas.chart_target
#print axioms Bolza.CurveAtlas.chart_target

#print Bolza.H0ComplexContinuous.globalTensor
#print axioms Bolza.H0ComplexContinuous.globalTensor

#print Bolza.H0ComplexContinuous.globalTensor_eq_localTensor
#print axioms Bolza.H0ComplexContinuous.globalTensor_eq_localTensor

#print Bolza.H0ComplexContinuous.localTensor_recover
#print axioms Bolza.H0ComplexContinuous.localTensor_recover

#print Bolza.H0ComplexContinuous.globalTensor_injective
#print axioms Bolza.H0ComplexContinuous.globalTensor_injective

#print Bolza.H0ComplexContinuous.infinity_model
#print axioms Bolza.H0ComplexContinuous.infinity_model

#print DifferentiableOn.contDiffOn
#print axioms DifferentiableOn.contDiffOn

#print contMDiffOn_of_mem_maximalAtlas
#print axioms contMDiffOn_of_mem_maximalAtlas

#print Bundle.Trivialization.contMDiffAt_section_iff
#print axioms Bundle.Trivialization.contMDiffAt_section_iff

#print ContMDiffAt.congr_of_eventuallyEq
#print axioms ContMDiffAt.congr_of_eventuallyEq

#print ContMDiffWithinAt.contMDiffAt
#print axioms ContMDiffWithinAt.contMDiffAt

