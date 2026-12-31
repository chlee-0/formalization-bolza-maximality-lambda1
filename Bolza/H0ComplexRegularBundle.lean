/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0ComplexTangentCoordinates
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
@[expose] public section
noncomputable section
set_option autoImplicit false
namespace Bolza.H0ComplexRegularBundle
open Bundle Topology
open scoped Bundle ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexTangentCoordinates
local notation "Ic" => 𝓘(ℂ, ℂ)

/-- Actual continuous complex-bilinear forms on the actual tangent fiber. -/
abbrev TensorFiber (p : Space) :=
  TangentSpace Ic p →L[ℂ] (TangentSpace Ic p →L[ℂ] ℂ)

/-- The model fiber for the actual two-Hom bundle. -/
abbrev TensorModel := ℂ →L[ℂ] (ℂ →L[ℂ] ℂ)

/-- Reuse the actual analytic complex tangent bundle. -/
theorem tangent_regular :
    ContMDiffVectorBundle ω ℂ (TangentSpace Ic : Space → Type) Ic := inferInstance

/-- Reuse the canonical trivial complex line, without a new line-bundle topology. -/
theorem line_regular :
    ContMDiffVectorBundle ω ℂ (Bundle.Trivial Space ℂ) Ic := inferInstance

/-- The first actual continuous Hom bundle is regular over the complex base. -/
theorem cotangent_regular :
    ContMDiffVectorBundle ω (ℂ →L[ℂ] ℂ)
      (fun p : Space => TangentSpace Ic p →L[ℂ] ℂ) Ic := inferInstance

/-- The second actual continuous Hom bundle is regular over the complex base. -/
theorem tensor_regular :
    ContMDiffVectorBundle ω TensorModel TensorFiber Ic := inferInstance

/-- ALL regular dependent sections of this actual complex bundle.
The identification with primitive holomorphic coefficients is a separate obligation. -/
abbrev RegularTensorSection := ContMDiffSection Ic TensorModel ω TensorFiber

/-- A section coefficient is its value on genuine tangent-trivialization inverse units. -/
def coefficientAt (s : RegularTensorSection) (i : Bool) (k : Kind) (p : Space) : ℂ :=
  s p ((tangentTriv i k).symmL ℂ p 1) ((tangentTriv i k).symmL ℂ p 1)
end Bolza.H0ComplexRegularBundle

namespace Bolza.H0ComplexRegularBundle
open Bundle Topology
open scoped Bundle ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexTangentCoordinates
local notation "Ic" => 𝓘(ℂ, ℂ)
set_option backward.isDefEq.respectTransparency false

/-- The canonical complex line trivialization. -/
def lineTriv : Trivialization ℂ (π ℂ (Bundle.Trivial Space ℂ)) :=
  Bundle.Trivial.trivialization Space ℂ

instance lineTriv_mem : MemTrivializationAtlas lineTriv where
  out := by
    change lineTriv ∈ ({lineTriv} : Set _)
    exact Set.mem_singleton _

theorem lineTriv_baseSet : lineTriv.baseSet=(Set.univ : Set Space) := rfl

/-- The first actual induced Hom trivialization. -/
def cotangentTriv (i : Bool) (k : Kind) :
    Trivialization (ℂ →L[ℂ] ℂ) (π (ℂ →L[ℂ] ℂ)
      (fun p : Space => TangentSpace Ic p →L[ℂ] ℂ)) :=
  (tangentTriv i k).continuousLinearMap (RingHom.id ℂ) lineTriv

instance cotangentTriv_mem (i : Bool) (k : Kind) :
    MemTrivializationAtlas (cotangentTriv i k) := by
  unfold cotangentTriv
  infer_instance

theorem cotangentTriv_baseSet (i : Bool) (k : Kind) :
    (cotangentTriv i k).baseSet=(chart i k).source := by
  simp only [cotangentTriv,Bundle.Trivialization.baseSet_continuousLinearMap,
    tangentTriv_baseSet,lineTriv_baseSet,Set.inter_univ]

/-- The second actual induced Hom trivialization. -/
def tensorTriv (i : Bool) (k : Kind) :
    Trivialization TensorModel (π TensorModel TensorFiber) :=
  (tangentTriv i k).continuousLinearMap (RingHom.id ℂ) (cotangentTriv i k)

instance tensorTriv_mem (i : Bool) (k : Kind) :
    MemTrivializationAtlas (tensorTriv i k) := by
  unfold tensorTriv
  infer_instance

theorem tensorTriv_baseSet (i : Bool) (k : Kind) :
    (tensorTriv i k).baseSet=(chart i k).source := by
  simp only [tensorTriv,Bundle.Trivialization.baseSet_continuousLinearMap,
    tangentTriv_baseSet,cotangentTriv_baseSet,Set.inter_self]

/-- Two actual induced Hom maps retain both genuine tangent inverse coordinates. -/
theorem tensorTriv_apply (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (φ : TensorFiber p) (z w : ℂ) :
    ((tensorTriv i k) (TotalSpace.mk' TensorModel p φ)).2 z w=
      φ ((tangentTriv i k).symmL ℂ p z) ((tangentTriv i k).symmL ℂ p w) := by
  have hm : p ∈ (cotangentTriv i k).baseSet := by
    rw [cotangentTriv_baseSet]
    exact hp
  unfold tensorTriv
  rw [Bundle.Trivialization.continuousLinearMap_apply]
  change ((cotangentTriv i k).continuousLinearMapAt ℂ p
      (φ ((tangentTriv i k).symmL ℂ p z))) w=_
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
  (R := ℂ) (cotangentTriv i k) hm]
  unfold cotangentTriv
  rw [Bundle.Trivialization.continuousLinearMap_apply]
  change lineTriv.continuousLinearMapAt ℂ p
      (φ ((tangentTriv i k).symmL ℂ p z) ((tangentTriv i k).symmL ℂ p w))=_
  rw [show lineTriv.continuousLinearMapAt ℂ p=ContinuousLinearMap.id ℂ ℂ from
    Bundle.Trivial.continuousLinearMapAt_trivialization ℂ Space ℂ p]
  rfl

/-- Every arbitrary form has the exact coefficient-times-model-coordinates formula. -/
theorem tensorTriv_apply_apply_eq (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (φ : TensorFiber p) (z w : ℂ) :
    ((tensorTriv i k) (TotalSpace.mk' TensorModel p φ)).2 z w=
      φ ((tangentTriv i k).symmL ℂ p 1) ((tangentTriv i k).symmL ℂ p 1)*z*w := by
  rw [tensorTriv_apply i k p hp φ z w]
  have hz : (tangentTriv i k).symmL ℂ p z=
      z • ((tangentTriv i k).symmL ℂ p 1) := by
    simpa only [smul_eq_mul,mul_one] using
      ((tangentTriv i k).symmL ℂ p).map_smul z (1 : ℂ)
  have hw : (tangentTriv i k).symmL ℂ p w=
      w • ((tangentTriv i k).symmL ℂ p 1) := by
    simpa only [smul_eq_mul,mul_one] using
      ((tangentTriv i k).symmL ℂ p).map_smul w (1 : ℂ)
  rw [hz,hw,φ.map_smul,IsSMulApply.smul_apply,
    (φ ((tangentTriv i k).symmL ℂ p 1)).map_smul]
  simp only [smul_eq_mul]
  ring

/-- The constant model product is a continuous complex-bilinear map. -/
def modelProduct : TensorModel :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.id ℂ ℂ)

/-- The entire model-fiber coordinate map is determined by its one coefficient. -/
theorem tensorTriv_coordinate_eq (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (φ : TensorFiber p) :
    ((tensorTriv i k) (TotalSpace.mk' TensorModel p φ)).2=
      (φ ((tangentTriv i k).symmL ℂ p 1) ((tangentTriv i k).symmL ℂ p 1)) • modelProduct := by
  apply ContinuousLinearMap.ext
  intro z
  apply ContinuousLinearMap.ext
  intro w
  rw [tensorTriv_apply_apply_eq i k p hp φ z w]
  simp only [modelProduct,ContinuousLinearMap.smulRight_apply,
    IsSMulApply.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul]
  ring
end Bolza.H0ComplexRegularBundle

run_cmd do
  for n in [
      ``Bolza.H0ComplexRegularBundle.TensorFiber,
      ``Bolza.H0ComplexRegularBundle.TensorModel,
      ``Bolza.H0ComplexRegularBundle.tangent_regular,
      ``Bolza.H0ComplexRegularBundle.line_regular,
      ``Bolza.H0ComplexRegularBundle.cotangent_regular,
      ``Bolza.H0ComplexRegularBundle.tensor_regular,
      ``Bolza.H0ComplexRegularBundle.RegularTensorSection,
      ``Bolza.H0ComplexRegularBundle.coefficientAt,
      ``Bolza.H0ComplexRegularBundle.lineTriv,
      ``Bolza.H0ComplexRegularBundle.lineTriv_mem,
      ``Bolza.H0ComplexRegularBundle.lineTriv_baseSet,
      ``Bolza.H0ComplexRegularBundle.cotangentTriv,
      ``Bolza.H0ComplexRegularBundle.cotangentTriv_mem,
      ``Bolza.H0ComplexRegularBundle.cotangentTriv_baseSet,
      ``Bolza.H0ComplexRegularBundle.tensorTriv,
      ``Bolza.H0ComplexRegularBundle.tensorTriv_mem,
      ``Bolza.H0ComplexRegularBundle.tensorTriv_baseSet,
      ``Bolza.H0ComplexRegularBundle.tensorTriv_apply,
      ``Bolza.H0ComplexRegularBundle.tensorTriv_apply_apply_eq,
      ``Bolza.H0ComplexRegularBundle.modelProduct,
      ``Bolza.H0ComplexRegularBundle.tensorTriv_coordinate_eq,
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv,
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv_mem,
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv_baseSet,
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv_coordinates,
      ``Bolza.H0ComplexTangentCoordinates.tangentTriv_inverse,
      ``Bolza.H0ComplexTangentCoordinates.infinity_model,
      ``Bolza.AnalyticAtlas.analytic_manifold,
      ``Bolza.CurveAtlas.chart_mem,
      ``Bundle.Trivialization.continuousLinearMap,
      ``Bundle.ContinuousLinearMap.memTrivializationAtlas,
      ``Bundle.Trivialization.baseSet_continuousLinearMap,
      ``Bundle.Trivialization.continuousLinearMap_apply,
      ``Bundle.Trivialization.continuousLinearMapAt_apply_of_mem,
      ``Bundle.Trivial.continuousLinearMapAt_trivialization,
      ``ContMDiffVectorBundle.continuousLinearMap,
      ``ContinuousLinearMap.smulRight,
      ``ContinuousLinearMap.smulRight_apply] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0ComplexRegularBundle.TensorFiber
#print axioms Bolza.H0ComplexRegularBundle.TensorFiber

#print Bolza.H0ComplexRegularBundle.TensorModel
#print axioms Bolza.H0ComplexRegularBundle.TensorModel

#print Bolza.H0ComplexRegularBundle.tangent_regular
#print axioms Bolza.H0ComplexRegularBundle.tangent_regular

#print Bolza.H0ComplexRegularBundle.line_regular
#print axioms Bolza.H0ComplexRegularBundle.line_regular

#print Bolza.H0ComplexRegularBundle.cotangent_regular
#print axioms Bolza.H0ComplexRegularBundle.cotangent_regular

#print Bolza.H0ComplexRegularBundle.tensor_regular
#print axioms Bolza.H0ComplexRegularBundle.tensor_regular

#print Bolza.H0ComplexRegularBundle.RegularTensorSection
#print axioms Bolza.H0ComplexRegularBundle.RegularTensorSection

#print Bolza.H0ComplexRegularBundle.coefficientAt
#print axioms Bolza.H0ComplexRegularBundle.coefficientAt

#print Bolza.H0ComplexRegularBundle.lineTriv
#print axioms Bolza.H0ComplexRegularBundle.lineTriv

#print Bolza.H0ComplexRegularBundle.lineTriv_mem
#print axioms Bolza.H0ComplexRegularBundle.lineTriv_mem

#print Bolza.H0ComplexRegularBundle.lineTriv_baseSet
#print axioms Bolza.H0ComplexRegularBundle.lineTriv_baseSet

#print Bolza.H0ComplexRegularBundle.cotangentTriv
#print axioms Bolza.H0ComplexRegularBundle.cotangentTriv

#print Bolza.H0ComplexRegularBundle.cotangentTriv_mem
#print axioms Bolza.H0ComplexRegularBundle.cotangentTriv_mem

#print Bolza.H0ComplexRegularBundle.cotangentTriv_baseSet
#print axioms Bolza.H0ComplexRegularBundle.cotangentTriv_baseSet

#print Bolza.H0ComplexRegularBundle.tensorTriv
#print axioms Bolza.H0ComplexRegularBundle.tensorTriv

#print Bolza.H0ComplexRegularBundle.tensorTriv_mem
#print axioms Bolza.H0ComplexRegularBundle.tensorTriv_mem

#print Bolza.H0ComplexRegularBundle.tensorTriv_baseSet
#print axioms Bolza.H0ComplexRegularBundle.tensorTriv_baseSet

#print Bolza.H0ComplexRegularBundle.tensorTriv_apply
#print axioms Bolza.H0ComplexRegularBundle.tensorTriv_apply

#print Bolza.H0ComplexRegularBundle.tensorTriv_apply_apply_eq
#print axioms Bolza.H0ComplexRegularBundle.tensorTriv_apply_apply_eq

#print Bolza.H0ComplexRegularBundle.modelProduct
#print axioms Bolza.H0ComplexRegularBundle.modelProduct

#print Bolza.H0ComplexRegularBundle.tensorTriv_coordinate_eq
#print axioms Bolza.H0ComplexRegularBundle.tensorTriv_coordinate_eq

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

#print Bolza.AnalyticAtlas.analytic_manifold
#print axioms Bolza.AnalyticAtlas.analytic_manifold

#print Bolza.CurveAtlas.chart_mem
#print axioms Bolza.CurveAtlas.chart_mem

#print Bundle.Trivialization.continuousLinearMap
#print axioms Bundle.Trivialization.continuousLinearMap

#print Bundle.ContinuousLinearMap.memTrivializationAtlas
#print axioms Bundle.ContinuousLinearMap.memTrivializationAtlas

#print Bundle.Trivialization.baseSet_continuousLinearMap
#print axioms Bundle.Trivialization.baseSet_continuousLinearMap

#print Bundle.Trivialization.continuousLinearMap_apply
#print axioms Bundle.Trivialization.continuousLinearMap_apply

#print Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
#print axioms Bundle.Trivialization.continuousLinearMapAt_apply_of_mem

#print Bundle.Trivial.continuousLinearMapAt_trivialization
#print axioms Bundle.Trivial.continuousLinearMapAt_trivialization

#print ContMDiffVectorBundle.continuousLinearMap
#print axioms ContMDiffVectorBundle.continuousLinearMap

#print ContinuousLinearMap.smulRight
#print axioms ContinuousLinearMap.smulRight

#print ContinuousLinearMap.smulRight_apply
#print axioms ContinuousLinearMap.smulRight_apply

