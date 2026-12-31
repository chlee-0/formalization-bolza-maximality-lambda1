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
namespace Bolza.H0ComplexContinuous
open Complex Topology
open scoped ContDiff Manifold
open GluedCurve CurveAtlas H0QuadraticSectionsPrepared
open H0ComplexChartTensors
local notation "Ic" => 𝓘(ℂ, ℂ)

/-- The continuous complex tensor uses the actual chart differential in both arguments. -/
def localTensor (Q : QuadraticSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    TangentSpace Ic p →L[ℂ] (TangentSpace Ic p →L[ℂ] ℂ) :=
  let u : TangentSpace Ic p →L[ℂ] ℂ := (coordinates i k p hp).toContinuousLinearMap
  eval Q i k (chart i k p) • (u.smulRight u)

theorem localTensor_apply (Q : QuadraticSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (v w : TangentSpace Ic p) :
    localTensor Q i k p hp v w=H0ComplexChartTensors.localTensor Q i k p hp v w := by
  change eval Q i k (chart i k p)*(coordinates i k p hp v*coordinates i k p hp w)=
    eval Q i k (chart i k p)*coordinates i k p hp v*coordinates i k p hp w
  ring

theorem localTensor_agree (Q : QuadraticSection) (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    localTensor Q i k p hp=localTensor Q j l p hq := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [localTensor_apply,localTensor_apply,H0ComplexChartTensors.localTensor_agree Q i j k l p hp hq]

theorem localTensor_recover (Q : QuadraticSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    localTensor Q i k p hp ((coordinates i k p hp).symm 1)
      ((coordinates i k p hp).symm 1)=eval Q i k (chart i k p) := by
  rw [localTensor_apply,H0ComplexChartTensors.localTensor_recover]

theorem localTensor_symmetric (Q : QuadraticSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (v w : TangentSpace Ic p) :
    localTensor Q i k p hp v w=localTensor Q i k p hp w v := by
  rw [localTensor_apply,localTensor_apply]
  change eval Q i k (chart i k p)*coordinates i k p hp v*coordinates i k p hp w=
    eval Q i k (chart i k p)*coordinates i k p hp w*coordinates i k p hp v
  ring

/-- All continuous forms on the actual fiber satisfy the rank-one formula. -/
theorem arbitrary_continuous_reconstruct (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source)
    (B : TangentSpace Ic p →L[ℂ] (TangentSpace Ic p →L[ℂ] ℂ)) (v w : TangentSpace Ic p) :
    B v w=B ((coordinates i k p hp).symm 1) ((coordinates i k p hp).symm 1)*
      coordinates i k p hp v*coordinates i k p hp w := by
  calc
    _=B ((coordinates i k p hp v) • ((coordinates i k p hp).symm 1))
        ((coordinates i k p hp w) • ((coordinates i k p hp).symm 1)) := by
      rw [← vector_reconstruct i k p hp v,← vector_reconstruct i k p hp w]
    _=_ := by
      rw [B.map_smul (coordinates i k p hp v) ((coordinates i k p hp).symm 1)]
      rw [IsSMulApply.smul_apply]
      rw [(B ((coordinates i k p hp).symm 1)).map_smul
        (coordinates i k p hp w) ((coordinates i k p hp).symm 1)]
      simp only [smul_eq_mul]
      ring

/-- Actual proved chart coverage selects a global dependent tensor field. -/
def globalTensor (Q : QuadraticSection) (p : Space) :
    TangentSpace Ic p →L[ℂ] (TangentSpace Ic p →L[ℂ] ℂ) :=
  localTensor Q (Classical.choose (cover p))
    (Classical.choose (Classical.choose_spec (cover p))) p
    (Classical.choose_spec (Classical.choose_spec (cover p)))

theorem globalTensor_eq_localTensor (Q : QuadraticSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) : globalTensor Q p=localTensor Q i k p hp := by
  exact localTensor_agree Q _ i _ k p _ hp

theorem globalTensor_injective : Function.Injective globalTensor := by
  intro Q R h
  apply section_ext
  funext i k w
  have ht : (w : ℂ) ∈ (chart i k).target := by
    rw [chart_target]
    exact w.property
  let p := (chart i k).symm (w : ℂ)
  have hp : p ∈ (chart i k).source := (chart i k).map_target ht
  let e := (coordinates i k p hp).symm 1
  have he := congrArg (fun s => s p e e) h
  rw [globalTensor_eq_localTensor Q i k p hp,globalTensor_eq_localTensor R i k p hp] at he
  change localTensor Q i k p hp ((coordinates i k p hp).symm 1)
      ((coordinates i k p hp).symm 1)=localTensor R i k p hp
      ((coordinates i k p hp).symm 1) ((coordinates i k p hp).symm 1) at he
  rw [localTensor_recover,localTensor_recover] at he
  have he' : eval Q i k (w : ℂ)=eval R i k (w : ℂ) := by
    simpa only [p,(chart i k).right_inv ht] using he
  simpa only [eval,extend,dif_pos w.property] using he'

theorem infinity_model :
    globalTensor (standard 2) infinity
      ((coordinates true .zero infinity infinity_chart).symm 1)
      ((coordinates true .zero infinity infinity_chart).symm 1)=4 := by
  rw [globalTensor_eq_localTensor (standard 2) true .zero infinity infinity_chart,
    localTensor_apply,H0ComplexChartTensors.infinity_model]
end Bolza.H0ComplexContinuous

run_cmd do
  for n in [
      ``Bolza.H0ComplexContinuous.localTensor,
      ``Bolza.H0ComplexContinuous.localTensor_apply,
      ``Bolza.H0ComplexContinuous.localTensor_agree,
      ``Bolza.H0ComplexContinuous.localTensor_recover,
      ``Bolza.H0ComplexContinuous.localTensor_symmetric,
      ``Bolza.H0ComplexContinuous.arbitrary_continuous_reconstruct,
      ``Bolza.H0ComplexContinuous.globalTensor,
      ``Bolza.H0ComplexContinuous.globalTensor_eq_localTensor,
      ``Bolza.H0ComplexContinuous.globalTensor_injective,
      ``Bolza.H0ComplexContinuous.infinity_model,
      ``Bolza.H0ComplexChartTensors.coordinates,
      ``Bolza.H0ComplexChartTensors.coordinates_change,
      ``Bolza.H0ComplexChartTensors.vector_reconstruct,
      ``Bolza.H0ComplexChartTensors.localTensor,
      ``Bolza.H0ComplexChartTensors.localTensor_agree,
      ``Bolza.H0ComplexChartTensors.localTensor_recover,
      ``Bolza.H0ComplexChartTensors.arbitrary_bilinear_reconstruct,
      ``Bolza.H0ComplexChartTensors.infinity_model,
      ``Bolza.CurveAtlas.cover,
      ``Bolza.CurveAtlas.chart_target,
      ``Bolza.H0QuadraticSectionsPrepared.section_ext,
      ``Bolza.H0QuadraticSectionsPrepared.eval,
      ``Bolza.H0QuadraticSectionsPrepared.extend,
      ``Bolza.H0QuadraticSectionsPrepared.standard,
      ``ContinuousLinearMap.smulRight,
      ``ContinuousLinearMap.smulRight_apply] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0ComplexContinuous.localTensor
#print axioms Bolza.H0ComplexContinuous.localTensor

#print Bolza.H0ComplexContinuous.localTensor_apply
#print axioms Bolza.H0ComplexContinuous.localTensor_apply

#print Bolza.H0ComplexContinuous.localTensor_agree
#print axioms Bolza.H0ComplexContinuous.localTensor_agree

#print Bolza.H0ComplexContinuous.localTensor_recover
#print axioms Bolza.H0ComplexContinuous.localTensor_recover

#print Bolza.H0ComplexContinuous.localTensor_symmetric
#print axioms Bolza.H0ComplexContinuous.localTensor_symmetric

#print Bolza.H0ComplexContinuous.arbitrary_continuous_reconstruct
#print axioms Bolza.H0ComplexContinuous.arbitrary_continuous_reconstruct

#print Bolza.H0ComplexContinuous.globalTensor
#print axioms Bolza.H0ComplexContinuous.globalTensor

#print Bolza.H0ComplexContinuous.globalTensor_eq_localTensor
#print axioms Bolza.H0ComplexContinuous.globalTensor_eq_localTensor

#print Bolza.H0ComplexContinuous.globalTensor_injective
#print axioms Bolza.H0ComplexContinuous.globalTensor_injective

#print Bolza.H0ComplexContinuous.infinity_model
#print axioms Bolza.H0ComplexContinuous.infinity_model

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

#print Bolza.CurveAtlas.cover
#print axioms Bolza.CurveAtlas.cover

#print Bolza.CurveAtlas.chart_target
#print axioms Bolza.CurveAtlas.chart_target

#print Bolza.H0QuadraticSectionsPrepared.section_ext
#print axioms Bolza.H0QuadraticSectionsPrepared.section_ext

#print Bolza.H0QuadraticSectionsPrepared.eval
#print axioms Bolza.H0QuadraticSectionsPrepared.eval

#print Bolza.H0QuadraticSectionsPrepared.extend
#print axioms Bolza.H0QuadraticSectionsPrepared.extend

#print Bolza.H0QuadraticSectionsPrepared.standard
#print axioms Bolza.H0QuadraticSectionsPrepared.standard

#print ContinuousLinearMap.smulRight
#print axioms ContinuousLinearMap.smulRight

#print ContinuousLinearMap.smulRight_apply
#print axioms ContinuousLinearMap.smulRight_apply

