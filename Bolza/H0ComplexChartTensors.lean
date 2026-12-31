/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0PrimitiveTensor
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0ComplexChartTensors
open Complex Topology
open scoped ContDiff Manifold
open GluedCurve CurveAtlas H0QuadraticSectionsPrepared
local notation "Ic" => 𝓘(ℂ, ℂ)

/-- The actual complex differential of an atlas chart, with its actual inverse. -/
def coordinates (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source) :
    TangentSpace Ic p ≃L[ℂ] ℂ :=
  (mdifferentiable_of_mem_atlas (I := Ic) (chart_mem i k)).mfderiv hp

/-- The complex tangent coordinates use the same literal multiplier as the real frame law. -/
theorem coordinates_change (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) (v : TangentSpace Ic p) :
    coordinates j l p hq v=FrameChange.multiplier i j k l p*coordinates i k p hp v := by
  have he := mdifferentiable_of_mem_atlas (I := Ic) (chart_mem i k)
  have hf := mdifferentiable_of_mem_atlas (I := Ic) (chart_mem j l)
  have h := mfderiv_comp_apply_of_eq (chart i k p) (hf.mdifferentiableAt hq)
    (he.mdifferentiableAt_symm ((chart i k).map_source hp)) ((chart i k).left_inv hp)
    (coordinates i k p hp v)
  rw [mfderiv_eq_fderiv] at h
  change fderiv ℂ (FrameChange.transition i j k l) (chart i k p) (coordinates i k p hp v)=
    coordinates j l p hq ((coordinates i k p hp).symm (coordinates i k p hp v)) at h
  rw [ContinuousLinearEquiv.symm_apply_apply,fderiv_eq_deriv_mul] at h
  exact h.symm

/-- Rank-one reconstruction uses actual complex chart coordinates, not a global dimension premise. -/
theorem vector_reconstruct (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (v : TangentSpace Ic p) :
    v=(coordinates i k p hp v) • ((coordinates i k p hp).symm 1) := by
  apply (coordinates i k p hp).injective
  rw [map_smul,ContinuousLinearEquiv.apply_symm_apply]
  simp [smul_eq_mul]

/-- Complex-bilinear local tensor of an arbitrary primitive on the actual complex tangent fiber. -/
def localTensor (Q : QuadraticSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    TangentSpace Ic p →ₗ[ℂ] TangentSpace Ic p →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun v w => eval Q i k (chart i k p)*
    coordinates i k p hp v*coordinates i k p hp w)
    (by intros; simp [map_add,add_mul,mul_add])
    (by intro c v w; rw [map_smul]; simp only [smul_eq_mul]; ring)
    (by intros; simp [map_add,add_mul,mul_add])
    (by intro c v w; rw [map_smul]; simp only [smul_eq_mul]; ring)

theorem localTensor_agree (Q : QuadraticSection) (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    localTensor Q i k p hp=localTensor Q j l p hq := by
  apply LinearMap.ext
  intro v
  apply LinearMap.ext
  intro w
  change eval Q i k (chart i k p)*coordinates i k p hp v*coordinates i k p hp w=
    eval Q j l (chart j l p)*coordinates j l p hq v*coordinates j l p hq w
  rw [coordinates_change i j k l p hp hq v,coordinates_change i j k l p hp hq w]
  symm
  calc
    _=(eval Q j l (chart j l p)*FrameChange.multiplier i j k l p^2)*
        coordinates i k p hp v*coordinates i k p hp w := by ring
    _=_ := by rw [H0PrimitiveTensor.covariance_at_point Q i j k l p hp hq]

theorem localTensor_recover (Q : QuadraticSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    localTensor Q i k p hp ((coordinates i k p hp).symm 1)
      ((coordinates i k p hp).symm 1)=eval Q i k (chart i k p) := by
  change eval Q i k (chart i k p)*coordinates i k p hp ((coordinates i k p hp).symm 1)*
    coordinates i k p hp ((coordinates i k p hp).symm 1)=_
  rw [ContinuousLinearEquiv.apply_symm_apply,mul_one,mul_one]

/-- Every complex-bilinear form on the actual fiber has its recovered rank-one coefficient. -/
theorem arbitrary_bilinear_reconstruct (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source)
    (B : TangentSpace Ic p →ₗ[ℂ] TangentSpace Ic p →ₗ[ℂ] ℂ) (v w : TangentSpace Ic p) :
    B v w=B ((coordinates i k p hp).symm 1) ((coordinates i k p hp).symm 1)*
      coordinates i k p hp v*coordinates i k p hp w := by
  calc
    _=B ((coordinates i k p hp v) • ((coordinates i k p hp).symm 1))
        ((coordinates i k p hp w) • ((coordinates i k p hp).symm 1)) := by
      rw [← vector_reconstruct i k p hp v,← vector_reconstruct i k p hp w]
    _=_ := by
      rw [B.map_smul (coordinates i k p hp v) ((coordinates i k p hp).symm 1)]
      rw [LinearMap.smul_apply]
      rw [(B ((coordinates i k p hp).symm 1)).map_smul
        (coordinates i k p hp w) ((coordinates i k p hp).symm 1)]
      simp only [smul_eq_mul]
      ring

/-- The actual complex tangent fiber retains the nonzero infinity q2 tensor. -/
theorem infinity_model :
    localTensor (standard 2) true .zero infinity infinity_chart
      ((coordinates true .zero infinity infinity_chart).symm 1)
      ((coordinates true .zero infinity infinity_chart).symm 1)=4 := by
  rw [localTensor_recover,QuadraticDifferential.infinity_coordinate,genuine_branch_model.2.1]
end Bolza.H0ComplexChartTensors

run_cmd do
  for n in [
      ``Bolza.H0ComplexChartTensors.coordinates,
      ``Bolza.H0ComplexChartTensors.coordinates_change,
      ``Bolza.H0ComplexChartTensors.vector_reconstruct,
      ``Bolza.H0ComplexChartTensors.localTensor,
      ``Bolza.H0ComplexChartTensors.localTensor_agree,
      ``Bolza.H0ComplexChartTensors.localTensor_recover,
      ``Bolza.H0ComplexChartTensors.arbitrary_bilinear_reconstruct,
      ``Bolza.H0ComplexChartTensors.infinity_model,
      ``Bolza.H0PrimitiveTensor.covariance_at_point,
      ``Bolza.H0PrimitiveTensor.localTensor,
      ``Bolza.H0PrimitiveTensor.localTensor_agree,
      ``Bolza.H0PrimitiveTensor.localTensor_recover,
      ``Bolza.FrameChange.multiplier,
      ``Bolza.FrameChange.transition,
      ``Bolza.AnalyticAtlas.analytic_manifold,
      ``Bolza.QuadraticDifferential.infinity_coordinate,
      ``Bolza.H0QuadraticSectionsPrepared.genuine_branch_model,
      ``Bolza.H0QuadraticSectionsPrepared.QuadraticSection,
      ``Bolza.H0QuadraticSectionsPrepared.eval,
      ``Bolza.H0QuadraticSectionsPrepared.standard,
      ``mdifferentiable_of_mem_atlas,
      ``OpenPartialHomeomorph.MDifferentiable.mfderiv,
      ``mfderiv_comp_apply_of_eq,
      ``mfderiv_eq_fderiv,
      ``fderiv_eq_deriv_mul] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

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

#print Bolza.H0PrimitiveTensor.covariance_at_point
#print axioms Bolza.H0PrimitiveTensor.covariance_at_point

#print Bolza.H0PrimitiveTensor.localTensor
#print axioms Bolza.H0PrimitiveTensor.localTensor

#print Bolza.H0PrimitiveTensor.localTensor_agree
#print axioms Bolza.H0PrimitiveTensor.localTensor_agree

#print Bolza.H0PrimitiveTensor.localTensor_recover
#print axioms Bolza.H0PrimitiveTensor.localTensor_recover

#print Bolza.FrameChange.multiplier
#print axioms Bolza.FrameChange.multiplier

#print Bolza.FrameChange.transition
#print axioms Bolza.FrameChange.transition

#print Bolza.AnalyticAtlas.analytic_manifold
#print axioms Bolza.AnalyticAtlas.analytic_manifold

#print Bolza.QuadraticDifferential.infinity_coordinate
#print axioms Bolza.QuadraticDifferential.infinity_coordinate

#print Bolza.H0QuadraticSectionsPrepared.genuine_branch_model
#print axioms Bolza.H0QuadraticSectionsPrepared.genuine_branch_model

#print Bolza.H0QuadraticSectionsPrepared.QuadraticSection
#print axioms Bolza.H0QuadraticSectionsPrepared.QuadraticSection

#print Bolza.H0QuadraticSectionsPrepared.eval
#print axioms Bolza.H0QuadraticSectionsPrepared.eval

#print Bolza.H0QuadraticSectionsPrepared.standard
#print axioms Bolza.H0QuadraticSectionsPrepared.standard

#print mdifferentiable_of_mem_atlas
#print axioms mdifferentiable_of_mem_atlas

#print OpenPartialHomeomorph.MDifferentiable.mfderiv
#print axioms OpenPartialHomeomorph.MDifferentiable.mfderiv

#print mfderiv_comp_apply_of_eq
#print axioms mfderiv_comp_apply_of_eq

#print mfderiv_eq_fderiv
#print axioms mfderiv_eq_fderiv

#print fderiv_eq_deriv_mul
#print axioms fderiv_eq_deriv_mul

