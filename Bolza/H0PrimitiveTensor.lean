/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0PrimitiveLinear
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0PrimitiveTensor
open Complex Topology
open scoped ContDiff Manifold
open GluedCurve CurveAtlas H0QuadraticSectionsPrepared
local notation "Ic" => 𝓘(ℝ, ℂ)

/-- Primitive covariance at an actual curve point in two genuine chart sources. -/
theorem covariance_at_point (Q : QuadraticSection) (i j : Bool) (k l : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    eval Q j l (chart j l p)*FrameChange.multiplier i j k l p^2=
      eval Q i k (chart i k p) := by
  have h := Q.covariance i j k l (chart i k p) (FrameChange.overlap i j k l p hp hq)
  change eval Q j l (chart j l ((chart i k).symm (chart i k p)))*
      FrameChange.multiplier i j k l p^2=eval Q i k (chart i k p) at h
  rw [(chart i k).left_inv hp] at h
  exact h

/-- An arbitrary primitive section evaluated as an actual real-tangent tensor. -/
def localTensor (Q : QuadraticSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    TangentSpace Ic p →ₗ[ℝ] TangentSpace Ic p →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun v w => eval Q i k (chart i k p)*
    LocalConformalFrame.coordinates i k p hp v*LocalConformalFrame.coordinates i k p hp w)
    (by intros; simp [map_add,add_mul,mul_add])
    (by intros; simp [map_smul,Complex.real_smul,mul_assoc,mul_left_comm])
    (by intros; simp [map_add,add_mul,mul_add])
    (by intros; simp [map_smul,Complex.real_smul,mul_assoc,mul_left_comm])

theorem localTensor_agree (Q : QuadraticSection) (i j : Bool) (k l : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    localTensor Q i k p hp=localTensor Q j l p hq := by
  ext v w
  change eval Q i k (chart i k p)*LocalConformalFrame.coordinates i k p hp v*
      LocalConformalFrame.coordinates i k p hp w=
    eval Q j l (chart j l p)*LocalConformalFrame.coordinates j l p hq v*
      LocalConformalFrame.coordinates j l p hq w
  rw [FrameChange.coordinates_change i j k l p hp hq v,
    FrameChange.coordinates_change i j k l p hp hq w]
  symm
  calc
    _=(eval Q j l (chart j l p)*FrameChange.multiplier i j k l p^2)*
        LocalConformalFrame.coordinates i k p hp v*
        LocalConformalFrame.coordinates i k p hp w := by ring
    _=_ := by rw [covariance_at_point Q i j k l p hp hq]

/-- Coefficient recovery needs no nonzero-section or nonzero-coefficient premise. -/
theorem localTensor_recover (Q : QuadraticSection) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) :
    localTensor Q i k p hp ((LocalConformalFrame.coordinates i k p hp).symm 1)
      ((LocalConformalFrame.coordinates i k p hp).symm 1)=eval Q i k (chart i k p) := by
  change eval Q i k (chart i k p)*
    LocalConformalFrame.coordinates i k p hp ((LocalConformalFrame.coordinates i k p hp).symm 1)*
    LocalConformalFrame.coordinates i k p hp ((LocalConformalFrame.coordinates i k p hp).symm 1)=_
  rw [ContinuousLinearEquiv.apply_symm_apply,mul_one,mul_one]

/-- The exact manuscript source fields, expressed through native primitive combinations. -/
def sourceSection (n : Fin 3) : QuadraticSection :=
  ![combine 1 (standard 0) (-1) (standard 2),
    combine Complex.I (standard 0) Complex.I (standard 2),
    combine 2 (standard 1) 0 (standard 0)] n

theorem sourceSection_eval (n : Fin 3) (i : Bool) (k : Kind) (w : ℂ)
    (hw : w ∈ parameters k) :
    eval (sourceSection n) i k w=QuadraticDifferential.sourceCoefficient n i k w := by
  fin_cases n <;>
    simp [sourceSection,combine_eval,standard_eval 0 i k w hw,
      standard_eval 1 i k w hw,standard_eval 2 i k w hw,
      QuadraticDifferential.sourceCoefficient] <;> ring

/-- Specialization uses v1=q0-q2,v2=i(q0+q2),v3=2q1,without changing normalization. -/
theorem localTensor_source (n : Fin 3) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) :
    localTensor (sourceSection n) i k p hp=QuadraticDifferential.localSourceTensor n i k p hp := by
  have hw : chart i k p ∈ parameters k := by
    change chart i k p ∈ (parameters k : Set ℂ)
    rw [← chart_target i k]
    exact (chart i k).map_source hp
  ext v w
  change eval (sourceSection n) i k (chart i k p)*LocalConformalFrame.coordinates i k p hp v*
      LocalConformalFrame.coordinates i k p hp w=
    QuadraticDifferential.sourceField n i k ⟨p,hp⟩*LocalConformalFrame.coordinates i k p hp v*
      LocalConformalFrame.coordinates i k p hp w
  rw [sourceSection_eval n i k (chart i k p) hw]
  rfl
end Bolza.H0PrimitiveTensor

namespace Bolza.H0PrimitiveTensor
open Complex Topology
open scoped ContDiff Manifold
open GluedCurve CurveAtlas H0QuadraticSectionsPrepared
local notation "Ic" => 𝓘(ℝ, ℂ)

/-- Symmetry holds on the actual tangent fiber for every primitive section. -/
theorem localTensor_symmetric (Q : QuadraticSection) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) (v w : TangentSpace Ic p) :
    localTensor Q i k p hp v w=localTensor Q i k p hp w v := by
  change eval Q i k (chart i k p)*LocalConformalFrame.coordinates i k p hp v*
      LocalConformalFrame.coordinates i k p hp w=
    eval Q i k (chart i k p)*LocalConformalFrame.coordinates i k p hp w*
      LocalConformalFrame.coordinates i k p hp v
  ring

/-- Raw q2 and manuscript v1,v3 have their distinct actual infinity tensor values. -/
theorem raw_source_infinity_model :
    let z := LocalConformalFrame.coordinates true .zero infinity infinity_chart
    let v := z.symm 1
    localTensor (standard 2) true .zero infinity infinity_chart v v=4 ∧
      localTensor (sourceSection 0) true .zero infinity infinity_chart v v= -4 ∧
      localTensor (sourceSection 2) true .zero infinity infinity_chart v v=0 := by
  dsimp only
  have hz := BranchChart.zero_in_domain
  refine ⟨?_,?_,?_⟩
  · rw [localTensor_recover,QuadraticDifferential.infinity_coordinate,genuine_branch_model.2.1]
  · rw [localTensor_recover,QuadraticDifferential.infinity_coordinate,sourceSection_eval 0 true .zero 0 hz]
    change QuadraticDifferential.coefficient 0 true .zero 0-
      QuadraticDifferential.coefficient 2 true .zero 0= -4
    rw [QuadraticDifferential.branch_models.2.1,QuadraticDifferential.branch_models.2.2.1]
    norm_num
  · rw [localTensor_recover,QuadraticDifferential.infinity_coordinate,sourceSection_eval 2 true .zero 0 hz]
    change 2*QuadraticDifferential.coefficient 1 true .zero 0=0
    rw [QuadraticDifferential.coefficient_infinity 1 0 hz]
    norm_num [BranchChart.unitRoot_zero]
end Bolza.H0PrimitiveTensor

run_cmd do
  for n in [
      ``Bolza.H0PrimitiveTensor.covariance_at_point,
      ``Bolza.H0PrimitiveTensor.localTensor,
      ``Bolza.H0PrimitiveTensor.localTensor_agree,
      ``Bolza.H0PrimitiveTensor.localTensor_recover,
      ``Bolza.H0PrimitiveTensor.sourceSection,
      ``Bolza.H0PrimitiveTensor.sourceSection_eval,
      ``Bolza.H0PrimitiveTensor.localTensor_source,
      ``Bolza.H0PrimitiveTensor.localTensor_symmetric,
      ``Bolza.H0PrimitiveTensor.raw_source_infinity_model,
      ``Bolza.FrameChange.overlap,
      ``Bolza.FrameChange.coordinates_change,
      ``Bolza.FrameChange.multiplier,
      ``Bolza.FrameChange.multiplier_ne_zero,
      ``Bolza.QuadraticDifferential.localSourceTensor,
      ``Bolza.QuadraticDifferential.sourceCoefficient,
      ``Bolza.QuadraticDifferential.sourceField,
      ``Bolza.QuadraticDifferential.infinity_coordinate,
      ``Bolza.QuadraticDifferential.sourceTensor,
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection,
      ``Bolza.H0QuadraticSectionsPrepared.eval,
      ``Bolza.H0QuadraticSectionsPrepared.standard,
      ``Bolza.H0QuadraticSectionsPrepared.standard_eval,
      ``Bolza.H0QuadraticSectionsPrepared.combine,
      ``Bolza.H0QuadraticSectionsPrepared.combine_eval,
      ``Bolza.H0QuadraticSectionsPrepared.genuine_branch_model,
      ``Bolza.H0PrimitiveLinear.basis_standard,
      ``Bolza.H0PrimitiveLinear.finrank_three] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0PrimitiveTensor.covariance_at_point
#print axioms Bolza.H0PrimitiveTensor.covariance_at_point

#print Bolza.H0PrimitiveTensor.localTensor
#print axioms Bolza.H0PrimitiveTensor.localTensor

#print Bolza.H0PrimitiveTensor.localTensor_agree
#print axioms Bolza.H0PrimitiveTensor.localTensor_agree

#print Bolza.H0PrimitiveTensor.localTensor_recover
#print axioms Bolza.H0PrimitiveTensor.localTensor_recover

#print Bolza.H0PrimitiveTensor.sourceSection
#print axioms Bolza.H0PrimitiveTensor.sourceSection

#print Bolza.H0PrimitiveTensor.sourceSection_eval
#print axioms Bolza.H0PrimitiveTensor.sourceSection_eval

#print Bolza.H0PrimitiveTensor.localTensor_source
#print axioms Bolza.H0PrimitiveTensor.localTensor_source

#print Bolza.H0PrimitiveTensor.localTensor_symmetric
#print axioms Bolza.H0PrimitiveTensor.localTensor_symmetric

#print Bolza.H0PrimitiveTensor.raw_source_infinity_model
#print axioms Bolza.H0PrimitiveTensor.raw_source_infinity_model

#print Bolza.FrameChange.overlap
#print axioms Bolza.FrameChange.overlap

#print Bolza.FrameChange.coordinates_change
#print axioms Bolza.FrameChange.coordinates_change

#print Bolza.FrameChange.multiplier
#print axioms Bolza.FrameChange.multiplier

#print Bolza.FrameChange.multiplier_ne_zero
#print axioms Bolza.FrameChange.multiplier_ne_zero

#print Bolza.QuadraticDifferential.localSourceTensor
#print axioms Bolza.QuadraticDifferential.localSourceTensor

#print Bolza.QuadraticDifferential.sourceCoefficient
#print axioms Bolza.QuadraticDifferential.sourceCoefficient

#print Bolza.QuadraticDifferential.sourceField
#print axioms Bolza.QuadraticDifferential.sourceField

#print Bolza.QuadraticDifferential.infinity_coordinate
#print axioms Bolza.QuadraticDifferential.infinity_coordinate

#print Bolza.QuadraticDifferential.sourceTensor
#print axioms Bolza.QuadraticDifferential.sourceTensor

#print Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print axioms Bolza.H0QuadraticSectionsPrepared.QuadraticSection

#print Bolza.H0QuadraticSectionsPrepared.eval
#print axioms Bolza.H0QuadraticSectionsPrepared.eval

#print Bolza.H0QuadraticSectionsPrepared.standard
#print axioms Bolza.H0QuadraticSectionsPrepared.standard

#print Bolza.H0QuadraticSectionsPrepared.standard_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.standard_eval

#print Bolza.H0QuadraticSectionsPrepared.combine
#print axioms Bolza.H0QuadraticSectionsPrepared.combine

#print Bolza.H0QuadraticSectionsPrepared.combine_eval
#print axioms Bolza.H0QuadraticSectionsPrepared.combine_eval

#print Bolza.H0QuadraticSectionsPrepared.genuine_branch_model
#print axioms Bolza.H0QuadraticSectionsPrepared.genuine_branch_model

#print Bolza.H0PrimitiveLinear.basis_standard
#print axioms Bolza.H0PrimitiveLinear.basis_standard

#print Bolza.H0PrimitiveLinear.finrank_three
#print axioms Bolza.H0PrimitiveLinear.finrank_three

