/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0RegularSectionBasis
public import Mathlib.Algebra.Algebra.RestrictScalars
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0Realification
open Complex Topology
open scoped ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexRegularBundle H0QuadraticSectionsPrepared
open H0PrimitiveGlobalRegularity H0PrimitiveInverse
local notation "Ic" => 𝓘(ℂ,ℂ)
local notation "Ir" => 𝓘(ℝ,ℂ)

local instance tangentRealModule (p : Space) : Module ℝ (TangentSpace Ic p) :=
  Module.restrictScalars ℝ ℂ _
local instance tangentRealTower (p : Space) : IsScalarTower ℝ ℂ (TangentSpace Ic p) :=
  IsScalarTower.restrictScalars ℝ ℂ _

/-- Restrict the actual complex chart differential, retaining its genuine inverse. -/
def realCoordinates (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    TangentSpace Ic p ≃L[ℝ] ℂ where
  __ := (H0ComplexChartTensors.coordinates i k p hp).toLinearEquiv.restrictScalars ℝ
  continuous_toFun := (H0ComplexChartTensors.coordinates i k p hp).continuous_toFun
  continuous_invFun := (H0ComplexChartTensors.coordinates i k p hp).continuous_invFun

/-- Compare the two actual tangent fibers through actual chart differentials. -/
def chartComparison (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    TangentSpace Ir p ≃L[ℝ] TangentSpace Ic p :=
  (LocalConformalFrame.coordinates i k p hp).trans (realCoordinates i k p hp).symm

theorem chartComparison_coordinates (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (v : TangentSpace Ir p) :
    H0ComplexChartTensors.coordinates i k p hp (chartComparison i k p hp v) =
      LocalConformalFrame.coordinates i k p hp v := by
  exact (realCoordinates i k p hp).apply_symm_apply _

/-- BOTH frame laws use the SAME actual multiplier, so the comparison is chart independent. -/
theorem chartComparison_independent (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    chartComparison i k p hp = chartComparison j l p hq := by
  apply ContinuousLinearEquiv.ext
  funext v
  apply (H0ComplexChartTensors.coordinates j l p hq).injective
  calc
    _ = FrameChange.multiplier i j k l p *
        H0ComplexChartTensors.coordinates i k p hp (chartComparison i k p hp v) :=
      H0ComplexChartTensors.coordinates_change i j k l p hp hq _
    _ = FrameChange.multiplier i j k l p * LocalConformalFrame.coordinates i k p hp v := by
      rw [chartComparison_coordinates]
    _ = LocalConformalFrame.coordinates j l p hq v :=
      (FrameChange.coordinates_change i j k l p hp hq v).symm
    _ = _ := (chartComparison_coordinates j l p hq v).symm

/-- Actual chart coverage supplies a choice-independent global dependent comparison. -/
def tangentComparison (p : Space) : TangentSpace Ir p ≃L[ℝ] TangentSpace Ic p :=
  chartComparison (Classical.choose (cover p))
    (Classical.choose (Classical.choose_spec (cover p))) p
    (Classical.choose_spec (Classical.choose_spec (cover p)))

theorem tangentComparison_eq_chart (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) : tangentComparison p = chartComparison i k p hp := by
  exact chartComparison_independent _ i _ k p _ hp

theorem tangentComparison_coordinates (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (v : TangentSpace Ir p) :
    H0ComplexChartTensors.coordinates i k p hp (tangentComparison p v) =
      LocalConformalFrame.coordinates i k p hp v := by
  rw [tangentComparison_eq_chart i k p hp]
  exact chartComparison_coordinates i k p hp v

/-- Actual inverse chart units correspond for EVERY complex model vector. -/
theorem tangentComparison_inverse_coordinates (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (z : ℂ) :
    tangentComparison p ((LocalConformalFrame.coordinates i k p hp).symm z) =
      (H0ComplexChartTensors.coordinates i k p hp).symm z := by
  apply (H0ComplexChartTensors.coordinates i k p hp).injective
  rw [tangentComparison_coordinates, ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Realify EVERY actual analytic section on the actual real tangent fibers. -/
def realTensor (s : RegularTensorSection) (p : Space) :
    TangentSpace Ir p →ₗ[ℝ] TangentSpace Ir p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => (s p (tangentComparison p v) (tangentComparison p w)).re)
    (by intros; simp [map_add])
    (by intros; simp [map_smul, Complex.real_smul])
    (by intros; simp [map_add])
    (by intros; simp [map_smul, Complex.real_smul])

/-- The realified field has the literal coefficient formula in EVERY actual chart. -/
theorem realTensor_in_chart (s : RegularTensorSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (v w : TangentSpace Ir p) :
    realTensor s p v w = (coefficientAt s i k p *
      LocalConformalFrame.coordinates i k p hp v *
      LocalConformalFrame.coordinates i k p hp w).re := by
  change (s p (tangentComparison p v) (tangentComparison p w)).re = _
  have h := H0ComplexContinuous.arbitrary_continuous_reconstruct i k p hp (s p)
    (tangentComparison p v) (tangentComparison p w)
  rw [tangentComparison_coordinates i k p hp v,
    tangentComparison_coordinates i k p hp w] at h
  simpa only [coefficientAt, H0ComplexTangentCoordinates.tangentTriv_inverse i k p hp 1]
    using congrArg Complex.re h

theorem realTensor_symmetric (s : RegularTensorSection) (p : Space)
    (v w : TangentSpace Ir p) : realTensor s p v w = realTensor s p w v := by
  obtain ⟨i,k,hp⟩ := cover p
  rw [realTensor_in_chart s i k p hp, realTensor_in_chart s i k p hp]
  congr 1
  ring

/-- The accepted forward map realifies to the existing actual primitive real-tangent tensor. -/
theorem realTensor_forward (Q : QuadraticSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (v w : TangentSpace Ir p) :
    realTensor (toRegularSection Q) p v w = (H0PrimitiveTensor.localTensor Q i k p hp v w).re := by
  have hc : coefficientAt (toRegularSection Q) i k p = eval Q i k (chart i k p) := by
    change H0ComplexContinuous.globalTensor Q p
      ((H0ComplexTangentCoordinates.tangentTriv i k).symmL ℂ p 1)
      ((H0ComplexTangentCoordinates.tangentTriv i k).symmL ℂ p 1) = _
    rw [H0ComplexTangentCoordinates.tangentTriv_inverse i k p hp 1,
      H0ComplexContinuous.globalTensor_eq_localTensor Q i k p hp,
      H0ComplexContinuous.localTensor_recover]
  rw [realTensor_in_chart _ i k p hp, hc]
  rfl

/-- ALL source-cover choices give the same exact manuscript real-part tensor. -/
theorem realTensor_source (n : Fin 3) (C : MeasurableFrame.Cover) (p : Space)
    (v w : TangentSpace Ir p) :
    realTensor (toRegularSection (H0PrimitiveTensor.sourceSection n)) p v w =
      (QuadraticDifferential.sourceTensor n C p v w).re := by
  obtain ⟨i,k,hp⟩ := cover p
  rw [realTensor_forward _ i k p hp, H0PrimitiveTensor.localTensor_source,
    QuadraticDifferential.sourceTensor_in_chart n C i k p hp]

/-- The actual real coordinate units retain both coefficient components and the negative trace. -/
theorem realTensor_unit_matrix (s : RegularTensorSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    let e := LocalConformalFrame.coordinates i k p hp
    realTensor s p (e.symm 1) (e.symm 1) = (coefficientAt s i k p).re ∧
    realTensor s p (e.symm 1) (e.symm Complex.I) = -(coefficientAt s i k p).im ∧
    realTensor s p (e.symm Complex.I) (e.symm Complex.I) = -(coefficientAt s i k p).re := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  all_goals rw [realTensor_in_chart s i k p hp]; simp [mul_assoc]
end Bolza.H0Realification

run_cmd do
  for n in [
      ``Bolza.H0Realification.realCoordinates,
      ``Bolza.H0Realification.chartComparison,
      ``Bolza.H0Realification.chartComparison_coordinates,
      ``Bolza.H0Realification.chartComparison_independent,
      ``Bolza.H0Realification.tangentComparison,
      ``Bolza.H0Realification.tangentComparison_eq_chart,
      ``Bolza.H0Realification.tangentComparison_coordinates,
      ``Bolza.H0Realification.tangentComparison_inverse_coordinates,
      ``Bolza.H0Realification.realTensor,
      ``Bolza.H0Realification.realTensor_in_chart,
      ``Bolza.H0Realification.realTensor_symmetric,
      ``Bolza.H0Realification.realTensor_forward,
      ``Bolza.H0Realification.realTensor_source,
      ``Bolza.H0Realification.realTensor_unit_matrix] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0Realification.realCoordinates
#print axioms Bolza.H0Realification.realCoordinates

#print Bolza.H0Realification.chartComparison
#print axioms Bolza.H0Realification.chartComparison

#print Bolza.H0Realification.chartComparison_coordinates
#print axioms Bolza.H0Realification.chartComparison_coordinates

#print Bolza.H0Realification.chartComparison_independent
#print axioms Bolza.H0Realification.chartComparison_independent

#print Bolza.H0Realification.tangentComparison
#print axioms Bolza.H0Realification.tangentComparison

#print Bolza.H0Realification.tangentComparison_eq_chart
#print axioms Bolza.H0Realification.tangentComparison_eq_chart

#print Bolza.H0Realification.tangentComparison_coordinates
#print axioms Bolza.H0Realification.tangentComparison_coordinates

#print Bolza.H0Realification.tangentComparison_inverse_coordinates
#print axioms Bolza.H0Realification.tangentComparison_inverse_coordinates

#print Bolza.H0Realification.realTensor
#print axioms Bolza.H0Realification.realTensor

#print Bolza.H0Realification.realTensor_in_chart
#print axioms Bolza.H0Realification.realTensor_in_chart

#print Bolza.H0Realification.realTensor_symmetric
#print axioms Bolza.H0Realification.realTensor_symmetric

#print Bolza.H0Realification.realTensor_forward
#print axioms Bolza.H0Realification.realTensor_forward

#print Bolza.H0Realification.realTensor_source
#print axioms Bolza.H0Realification.realTensor_source

#print Bolza.H0Realification.realTensor_unit_matrix
#print axioms Bolza.H0Realification.realTensor_unit_matrix

