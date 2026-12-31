/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0ComplexRegularBundle
public import Bolza.H0ComplexContinuous
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0RegularSectionCoefficients
open Bundle Topology
open scoped Bundle ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexRegularBundle H0ComplexTangentCoordinates
local notation "Ic" => 𝓘(ℂ, ℂ)

/-- The scalar coefficient in an actual inverse chart; no image predicate is imposed. -/
def parameterCoefficient (s : RegularTensorSection) (i : Bool) (k : Kind) (w : ℂ) : ℂ :=
  coefficientAt s i k ((chart i k).symm w)

/-- Actual arbitrary-section model coordinates yield analytic coefficients on genuine sources. -/
theorem coefficientAt_regular_on (s : RegularTensorSection) (i : Bool) (k : Kind) :
    ContMDiffOn Ic Ic ω (coefficientAt s i k) (chart i k).source := by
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
  intro p hp
  have hb : p ∈ (tensorTriv i k).baseSet := by
    rw [tensorTriv_baseSet]
    exact hp
  have hs : ContMDiffAt Ic ((Ic).prod 𝓘(ℂ, TensorModel)) ω
      (fun x : Space => TotalSpace.mk' TensorModel x (s x)) p := s.contMDiff.contMDiffAt
  have hm := (Bundle.Trivialization.contMDiffAt_section_iff
    (IB := Ic) (F := TensorModel) (E := TensorFiber) (n := ω)
    (s := fun x => s x) (tensorTriv i k) hb).mp hs
  have h1 : ContMDiffAt Ic Ic ω (fun _ : Space => (1 : ℂ)) p := contMDiffAt_const
  have he := (hm.clm_apply h1).clm_apply h1
  have hc : ContMDiffAt Ic Ic ω (coefficientAt s i k) p := by
    apply he.congr_of_eventuallyEq
    filter_upwards [(chart i k).open_source.mem_nhds hp] with y hy
    simpa only [coefficientAt] using (tensorTriv_apply i k y hy (s y) 1 1).symm
  exact hc.contMDiffWithinAt

/-- The actual inverse chart transports coefficient regularity to its open target. -/
theorem parameterCoefficient_regular_on (s : RegularTensorSection) (i : Bool) (k : Kind) :
    ContMDiffOn Ic Ic ω (parameterCoefficient s i k) (parameters k) := by
  have hi : ContMDiffOn Ic Ic ω (chart i k).symm (chart i k).target :=
    contMDiffOn_symm_of_mem_maximalAtlas (I := Ic) (n := ω)
      (StructureGroupoid.subset_maximalAtlas _ (chart_mem i k))
  have hh := (coefficientAt_regular_on s i k).comp hi (fun _ hw => (chart i k).map_target hw)
  unfold parameterCoefficient
  simpa only [chart_target, Function.comp_def] using hh

/-- Holomorphy is required only on the parameter target, never across its boundary. -/
theorem parameterCoefficient_holomorphic (s : RegularTensorSection) (i : Bool) (k : Kind) :
    DifferentiableOn ℂ (parameterCoefficient s i k) (parameters k) := by
  exact (parameterCoefficient_regular_on s i k).contDiffOn.differentiableOn (by simp)

/-- Every actual regular section has the SAME actual transition square law. -/
theorem coefficientAt_overlap (s : RegularTensorSection) (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    coefficientAt s i k p = coefficientAt s j l p *
      (FrameChange.multiplier i j k l p)^2 := by
  have hc := H0ComplexChartTensors.coordinates_change i j k l p hp hq
    ((H0ComplexChartTensors.coordinates i k p hp).symm 1)
  have hc' : H0ComplexChartTensors.coordinates j l p hq
      ((H0ComplexChartTensors.coordinates i k p hp).symm 1) =
        FrameChange.multiplier i j k l p := by
    simpa only [ContinuousLinearEquiv.apply_symm_apply, mul_one] using hc
  have h := H0ComplexContinuous.arbitrary_continuous_reconstruct j l p hq (s p)
    ((H0ComplexChartTensors.coordinates i k p hp).symm 1)
    ((H0ComplexChartTensors.coordinates i k p hp).symm 1)
  simpa only [coefficientAt, tangentTriv_inverse i k p hp 1,
    tangentTriv_inverse j l p hq 1, hc', pow_two, mul_assoc] using h

/-- On genuine chart points the inverse-chart coefficients retain that square law. -/
theorem parameterCoefficient_covariance_at_point (s : RegularTensorSection)
    (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    parameterCoefficient s i k (chart i k p) =
      parameterCoefficient s j l (chart j l p) * (FrameChange.multiplier i j k l p)^2 := by
  simpa only [parameterCoefficient, (chart i k).left_inv hp, (chart j l).left_inv hq]
    using coefficientAt_overlap s i j k l p hp hq
end Bolza.H0RegularSectionCoefficients

run_cmd do
  for n in [
      ``Bolza.H0RegularSectionCoefficients.parameterCoefficient,
      ``Bolza.H0RegularSectionCoefficients.coefficientAt_regular_on,
      ``Bolza.H0RegularSectionCoefficients.parameterCoefficient_regular_on,
      ``Bolza.H0RegularSectionCoefficients.parameterCoefficient_holomorphic,
      ``Bolza.H0RegularSectionCoefficients.coefficientAt_overlap,
      ``Bolza.H0RegularSectionCoefficients.parameterCoefficient_covariance_at_point] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0RegularSectionCoefficients.parameterCoefficient
#print axioms Bolza.H0RegularSectionCoefficients.parameterCoefficient

#print Bolza.H0RegularSectionCoefficients.coefficientAt_regular_on
#print axioms Bolza.H0RegularSectionCoefficients.coefficientAt_regular_on

#print Bolza.H0RegularSectionCoefficients.parameterCoefficient_regular_on
#print axioms Bolza.H0RegularSectionCoefficients.parameterCoefficient_regular_on

#print Bolza.H0RegularSectionCoefficients.parameterCoefficient_holomorphic
#print axioms Bolza.H0RegularSectionCoefficients.parameterCoefficient_holomorphic

#print Bolza.H0RegularSectionCoefficients.coefficientAt_overlap
#print axioms Bolza.H0RegularSectionCoefficients.coefficientAt_overlap

#print Bolza.H0RegularSectionCoefficients.parameterCoefficient_covariance_at_point
#print axioms Bolza.H0RegularSectionCoefficients.parameterCoefficient_covariance_at_point

