/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0ComplexChartTensors
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0ComplexTangentCoordinates
open Bundle Topology
open scoped Bundle ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexChartTensors
local notation "Ic" => 𝓘(ℂ, ℂ)

/-- The genuine tangent-core trivialization indexed by an actual curve chart. -/
def tangentTriv (i : Bool) (k : Kind) :
    Trivialization ℂ (π ℂ (TangentSpace Ic : Space → Type)) :=
  (tangentBundleCore Ic Space).localTriv ⟨chart i k, chart_mem i k⟩

instance tangentTriv_mem (i : Bool) (k : Kind) :
    MemTrivializationAtlas (tangentTriv i k) where
  out := ⟨⟨chart i k, chart_mem i k⟩, rfl⟩

theorem tangentTriv_baseSet (i : Bool) (k : Kind) :
    (tangentTriv i k).baseSet = (chart i k).source := rfl

/-- The actual all-chart bundle coordinate is the already proved complex differential. -/
theorem tangentTriv_coordinates (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    (tangentTriv i k).continuousLinearMapAt ℂ p =
      (coordinates i k p hp).toContinuousLinearMap := by
  have hm := (mdifferentiable_of_mem_atlas (I := Ic) (chart_mem i k)).mdifferentiableAt hp
  unfold tangentTriv
  rw [(tangentBundleCore Ic Space).localTriv_continuousLinearMapAt hp]
  change _ = mfderiv Ic Ic (chart i k) p
  simp only [tangentBundleCore_indexAt,tangentBundleCore_coordChange,
    mfderiv,hm,mfld_simps,ite_true] <;>
    (apply ContinuousLinearMap.ext; intro v; rfl)

/-- Inverse coordinates follow from the forward identity and the genuine roundtrip. -/
theorem tangentTriv_inverse (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (z : ℂ) :
    (tangentTriv i k).symmL ℂ p z = (coordinates i k p hp).symm z := by
  apply (coordinates i k p hp).injective
  have h := Bundle.Trivialization.continuousLinearMapAt_symmL (R := ℂ)
    (tangentTriv i k) hp z
  rw [tangentTriv_coordinates i k p hp] at h
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h
end Bolza.H0ComplexTangentCoordinates

namespace Bolza.H0ComplexTangentCoordinates
open GluedCurve CurveAtlas

/-- The actual tangent-bundle inverse coordinate unit retains the nonzero infinity q2 tensor. -/
theorem infinity_model :
    H0ComplexChartTensors.localTensor (H0QuadraticSectionsPrepared.standard 2)
      true .zero infinity infinity_chart
      ((tangentTriv true .zero).symmL ℂ infinity 1)
      ((tangentTriv true .zero).symmL ℂ infinity 1)=4 := by
  rw [tangentTriv_inverse true .zero infinity infinity_chart 1]
  exact H0ComplexChartTensors.infinity_model
end Bolza.H0ComplexTangentCoordinates

run_cmd do
  for n in [
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv,
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv_mem,
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv_baseSet,
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv_coordinates,
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv_inverse,
      ``Bolza.H0ComplexTangentCoordinates.infinity_model,
      ``Bolza.H0ComplexChartTensors.coordinates,
      ``Bolza.H0ComplexChartTensors.coordinates_change,
      ``Bolza.H0ComplexChartTensors.vector_reconstruct,
      ``Bolza.H0ComplexChartTensors.localTensor,
      ``Bolza.H0ComplexChartTensors.localTensor_agree,
      ``Bolza.H0ComplexChartTensors.localTensor_recover,
      ``Bolza.H0ComplexChartTensors.arbitrary_bilinear_reconstruct,
      ``Bolza.H0ComplexChartTensors.infinity_model,
      ``Bolza.CurveAtlas.chart_mem,
      ``Bolza.CurveAtlas.infinity_chart,
      ``Bolza.H0QuadraticSectionsPrepared.standard,
      ``VectorBundleCore.localTriv_continuousLinearMapAt,
      ``Bundle.Trivialization.continuousLinearMapAt_symmL,
      ``OpenPartialHomeomorph.MDifferentiable.mfderiv,
      ``TangentBundle.continuousLinearMapAt_trivializationAt,
      ``TangentBundle.symmL_trivializationAt,
      ``mfderiv] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0ComplexTangentCoordinates.tangentTriv
#print axioms Bolza.H0ComplexTangentCoordinates.tangentTriv

#print Bolza.H0ComplexTangentCoordinates.tangentTriv_mem
#print axioms Bolza.H0ComplexTangentCoordinates.tangentTriv_mem

#print Bolza.H0ComplexTangentCoordinates.tangentTriv_baseSet
#print axioms Bolza.H0ComplexTangentCoordinates.tangentTriv_baseSet

#print Bolza.H0ComplexTangentCoordinates.tangentTriv_coordinates
#print axioms Bolza.H0ComplexTangentCoordinates.tangentTriv_coordinates

#print Bolza.H0ComplexTangentCoordinates.tangentTriv_inverse
#print axioms Bolza.H0ComplexTangentCoordinates.tangentTriv_inverse

#print Bolza.H0ComplexTangentCoordinates.infinity_model
#print axioms Bolza.H0ComplexTangentCoordinates.infinity_model

#print Bolza.H0ComplexChartTensors.coordinates
#print axioms Bolza.H0ComplexChartTensors.coordinates

#print Bolza.H0ComplexChartTensors.coordinates_change
#print axioms Bolza.H0ComplexChartTensors.coordinates_change

#print Bolza.H0ComplexChartTensors.vector_reconstruct
#print axioms Bolza.H0ComplexChartTensors.vector_reconstruct

#print Bolza.H0ComplexChartTensors.localTensor
#print axioms Bolza.H0ComplexChartTensors.localTensor

#print Bolza.H0ComplexChartTensors.localTensor_agree
#print axioms Bolza.H0ComplexChartTensors.localTensor_agree

#print Bolza.H0ComplexChartTensors.localTensor_recover
#print axioms Bolza.H0ComplexChartTensors.localTensor_recover

#print Bolza.H0ComplexChartTensors.arbitrary_bilinear_reconstruct
#print axioms Bolza.H0ComplexChartTensors.arbitrary_bilinear_reconstruct

#print Bolza.H0ComplexChartTensors.infinity_model
#print axioms Bolza.H0ComplexChartTensors.infinity_model

#print Bolza.CurveAtlas.chart_mem
#print axioms Bolza.CurveAtlas.chart_mem

#print Bolza.CurveAtlas.infinity_chart
#print axioms Bolza.CurveAtlas.infinity_chart

#print Bolza.H0QuadraticSectionsPrepared.standard
#print axioms Bolza.H0QuadraticSectionsPrepared.standard

#print VectorBundleCore.localTriv_continuousLinearMapAt
#print axioms VectorBundleCore.localTriv_continuousLinearMapAt

#print Bundle.Trivialization.continuousLinearMapAt_symmL
#print axioms Bundle.Trivialization.continuousLinearMapAt_symmL

#print OpenPartialHomeomorph.MDifferentiable.mfderiv
#print axioms OpenPartialHomeomorph.MDifferentiable.mfderiv

#print TangentBundle.continuousLinearMapAt_trivializationAt
#print axioms TangentBundle.continuousLinearMapAt_trivializationAt

#print TangentBundle.symmL_trivializationAt
#print axioms TangentBundle.symmL_trivializationAt

#print mfderiv
#print axioms mfderiv

