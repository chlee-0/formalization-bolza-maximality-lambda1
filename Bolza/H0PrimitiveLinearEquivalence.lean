/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0PrimitiveInverse
public import Bolza.H0ComplexRegularBundle
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0PrimitiveLinearEquivalence
open GluedCurve CurveAtlas H0ComplexRegularBundle H0QuadraticSectionsPrepared
open H0PrimitiveGlobalRegularity H0PrimitiveInverse

/-- Canonical cotangent continuity is in scope before native scalar-section heads. -/
local instance canonicalCotAdd : ∀ x : Space,
    ContinuousAdd (TangentSpace (modelWithCornersSelf ℂ ℂ) x →L[ℂ] ℂ) :=
  fun x => (ContinuousLinearMap.isTopologicalAddGroup
    (E := TangentSpace (modelWithCornersSelf ℂ ℂ) x) (F := ℂ) (σ := RingHom.id ℂ)).toContinuousAdd

/-- Production addition law for the actual forward function on ALL primitives. -/
theorem toRegularSection_add (Q R : QuadraticSection) :
    toRegularSection (Q + R) = toRegularSection Q + toRegularSection R := by
  apply DFunLike.ext
  intro p
  change H0ComplexContinuous.globalTensor (Q + R) p =
    H0ComplexContinuous.globalTensor Q p + H0ComplexContinuous.globalTensor R p
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨i, k, hp⟩ := cover p
  change H0ComplexContinuous.globalTensor (Q + R) p v w =
    H0ComplexContinuous.globalTensor Q p v w + H0ComplexContinuous.globalTensor R p v w
  rw [H0ComplexContinuous.globalTensor_eq_localTensor (Q + R) i k p hp,
    H0ComplexContinuous.globalTensor_eq_localTensor Q i k p hp,
    H0ComplexContinuous.globalTensor_eq_localTensor R i k p hp,
    H0ComplexContinuous.localTensor_apply, H0ComplexContinuous.localTensor_apply,
    H0ComplexContinuous.localTensor_apply]
  change eval (Q + R) i k (chart i k p) *
      H0ComplexChartTensors.coordinates i k p hp v * H0ComplexChartTensors.coordinates i k p hp w =
    eval Q i k (chart i k p) * H0ComplexChartTensors.coordinates i k p hp v *
        H0ComplexChartTensors.coordinates i k p hp w +
      eval R i k (chart i k p) * H0ComplexChartTensors.coordinates i k p hp v *
        H0ComplexChartTensors.coordinates i k p hp w
  rw [H0PrimitiveLinear.eval_add]
  ring

/-- Production scalar law uses the native complex module structures. -/
theorem toRegularSection_smul (a : ℂ) (Q : QuadraticSection) :
    toRegularSection (a • Q) = a • toRegularSection Q := by
  apply DFunLike.ext
  intro p
  change H0ComplexContinuous.globalTensor (a • Q) p = a • H0ComplexContinuous.globalTensor Q p
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  obtain ⟨i, k, hp⟩ := cover p
  change H0ComplexContinuous.globalTensor (a • Q) p v w = a * H0ComplexContinuous.globalTensor Q p v w
  rw [H0ComplexContinuous.globalTensor_eq_localTensor (a • Q) i k p hp,
    H0ComplexContinuous.globalTensor_eq_localTensor Q i k p hp,
    H0ComplexContinuous.localTensor_apply, H0ComplexContinuous.localTensor_apply]
  change eval (a • Q) i k (chart i k p) *
      H0ComplexChartTensors.coordinates i k p hp v * H0ComplexChartTensors.coordinates i k p hp w =
    a * (eval Q i k (chart i k p) * H0ComplexChartTensors.coordinates i k p hp v *
      H0ComplexChartTensors.coordinates i k p hp w)
  rw [H0PrimitiveLinear.eval_smul]
  ring

/-- The actual forward function packaged as a complex linear map. -/
def toRegularLinear : QuadraticSection →ₗ[ℂ] RegularTensorSection where
  toFun := toRegularSection
  map_add' := toRegularSection_add
  map_smul' := toRegularSection_smul

/-- Retain the actual inverse constructor and BOTH previously proved function laws. -/
def regularLinearEquiv : QuadraticSection ≃ₗ[ℂ] RegularTensorSection where
  toFun := toRegularSection
  invFun := fromRegularSection
  left_inv := fromRegularSection_toRegularSection
  right_inv := toRegularSection_fromRegularSection
  map_add' := toRegularSection_add
  map_smul' := toRegularSection_smul

/-- The inverse linear map has the explicit actual primitive constructor. -/
def fromRegularLinear : RegularTensorSection →ₗ[ℂ] QuadraticSection :=
  regularLinearEquiv.symm.toLinearMap

theorem toRegularLinear_apply (Q : QuadraticSection) :
    toRegularLinear Q = toRegularSection Q := rfl

theorem fromRegularLinear_apply (s : RegularTensorSection) :
    fromRegularLinear s = fromRegularSection s := rfl
end Bolza.H0PrimitiveLinearEquivalence

run_cmd do
  for n in [
      ``Bolza.H0PrimitiveLinearEquivalence.toRegularSection_add,
      ``Bolza.H0PrimitiveLinearEquivalence.toRegularSection_smul,
      ``Bolza.H0PrimitiveLinearEquivalence.toRegularLinear,
      ``Bolza.H0PrimitiveLinearEquivalence.regularLinearEquiv,
      ``Bolza.H0PrimitiveLinearEquivalence.fromRegularLinear,
      ``Bolza.H0PrimitiveLinearEquivalence.toRegularLinear_apply,
      ``Bolza.H0PrimitiveLinearEquivalence.fromRegularLinear_apply] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0PrimitiveLinearEquivalence.toRegularSection_add
#print axioms Bolza.H0PrimitiveLinearEquivalence.toRegularSection_add

#print Bolza.H0PrimitiveLinearEquivalence.toRegularSection_smul
#print axioms Bolza.H0PrimitiveLinearEquivalence.toRegularSection_smul

#print Bolza.H0PrimitiveLinearEquivalence.toRegularLinear
#print axioms Bolza.H0PrimitiveLinearEquivalence.toRegularLinear

#print Bolza.H0PrimitiveLinearEquivalence.regularLinearEquiv
#print axioms Bolza.H0PrimitiveLinearEquivalence.regularLinearEquiv

#print Bolza.H0PrimitiveLinearEquivalence.fromRegularLinear
#print axioms Bolza.H0PrimitiveLinearEquivalence.fromRegularLinear

#print Bolza.H0PrimitiveLinearEquivalence.toRegularLinear_apply
#print axioms Bolza.H0PrimitiveLinearEquivalence.toRegularLinear_apply

#print Bolza.H0PrimitiveLinearEquivalence.fromRegularLinear_apply
#print axioms Bolza.H0PrimitiveLinearEquivalence.fromRegularLinear_apply

