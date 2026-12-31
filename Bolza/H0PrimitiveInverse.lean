/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0RegularSectionCoefficients
public import Bolza.H0PrimitiveGlobalRegularity
public import Mathlib.Analysis.Calculus.FDeriv.Congr
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0PrimitiveInverse
open Bundle Topology
open scoped Bundle ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexRegularBundle H0ComplexTangentCoordinates
open H0QuadraticSectionsPrepared H0RegularSectionCoefficients H0PrimitiveGlobalRegularity

/-- Store the actual inverse-chart coefficients on the genuine parameter subtypes. -/
def coefficients (s : RegularTensorSection) :
    ∀ (i : Bool) (k : Kind), parameters k → ℂ :=
  fun i k w => parameterCoefficient s i k w.val

/-- The required ambient zero extension agrees with the actual coefficient on its target. -/
theorem extend_coefficients_on_target (s : RegularTensorSection) (i : Bool) (k : Kind)
    (w : ℂ) (hw : w ∈ (parameters k : Set ℂ)) :
    extend (coefficients s) i k w = parameterCoefficient s i k w := by
  classical
  simp only [extend, coefficients]
  split_ifs with h <;> simp_all

/-- No differentiability of the zero extension outside its open target is used. -/
theorem extend_coefficients_holomorphic (s : RegularTensorSection) (i : Bool) (k : Kind) :
    DifferentiableOn ℂ (extend (coefficients s) i k) (parameters k) := by
  apply (parameterCoefficient_holomorphic s i k).congr
  intro w hw
  exact extend_coefficients_on_target s i k w hw

/-- Genuine transition-source points turn pointwise covariance into the primitive field. -/
theorem extend_coefficients_covariance (s : RegularTensorSection) (i j : Bool) (k l : Kind)
    (w : ℂ) (hw : w ∈ ((chart i k).symm.trans (chart j l)).source) :
    extend (coefficients s) j l (FrameChange.transition i j k l w) *
      deriv (FrameChange.transition i j k l) w ^ 2 = extend (coefficients s) i k w := by
  change w ∈ (chart i k).target ∧ (chart i k).symm w ∈ (chart j l).source at hw
  let p := (chart i k).symm w
  have hp : p ∈ (chart i k).source := (chart i k).map_target hw.1
  have hq : p ∈ (chart j l).source := hw.2
  have he : chart i k p = w := (chart i k).right_inv hw.1
  have ht : FrameChange.transition i j k l w = chart j l p := rfl
  have hwi : w ∈ (parameters k : Set ℂ) := by
    simpa only [chart_target] using hw.1
  have hwj : FrameChange.transition i j k l w ∈ (parameters l : Set ℂ) := by
    rw [ht]
    simpa only [chart_target] using (chart j l).map_source hq
  rw [extend_coefficients_on_target s j l _ hwj, extend_coefficients_on_target s i k w hwi, ht]
  have h := parameterCoefficient_covariance_at_point s i j k l p hp hq
  change parameterCoefficient s i k (chart i k p) =
    parameterCoefficient s j l (chart j l p) *
      deriv (FrameChange.transition i j k l) (chart i k p) ^ 2 at h
  rw [he] at h
  exact h.symm

/-- An actual primitive section is constructed from every actual analytic dependent section. -/
def fromRegularSection (s : RegularTensorSection) : QuadraticSection where
  coefficients := coefficients s
  holomorphic := extend_coefficients_holomorphic s
  covariance := extend_coefficients_covariance s

/-- At every genuine chart point, the constructed primitive has the original fiber coefficient. -/
theorem eval_from_on_chart (s : RegularTensorSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    eval (fromRegularSection s) i k (chart i k p) = coefficientAt s i k p := by
  have hw : chart i k p ∈ (parameters k : Set ℂ) := by
    simpa only [chart_target] using (chart i k).map_source hp
  change extend (coefficients s) i k (chart i k p) = coefficientAt s i k p
  rw [extend_coefficients_on_target s i k _ hw, parameterCoefficient, (chart i k).left_inv hp]

/-- Both forms are compared in the SAME actual tangent fiber at every point. -/
theorem toRegularSection_fromRegularSection (s : RegularTensorSection) :
    toRegularSection (fromRegularSection s) = s := by
  apply DFunLike.ext
  intro p
  change H0ComplexContinuous.globalTensor (fromRegularSection s) p = s p
  obtain ⟨i, k, hp⟩ := cover p
  rw [H0ComplexContinuous.globalTensor_eq_localTensor (fromRegularSection s) i k p hp]
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [H0ComplexContinuous.localTensor_apply]
  change eval (fromRegularSection s) i k (chart i k p) *
      H0ComplexChartTensors.coordinates i k p hp v *
      H0ComplexChartTensors.coordinates i k p hp w = s p v w
  rw [eval_from_on_chart s i k p hp]
  have h := H0ComplexContinuous.arbitrary_continuous_reconstruct i k p hp (s p) v w
  simpa only [coefficientAt, tangentTriv_inverse i k p hp 1] using h.symm

/-- The second inverse law follows from the independently proved forward injectivity. -/
theorem fromRegularSection_toRegularSection (Q : QuadraticSection) :
    fromRegularSection (toRegularSection Q) = Q := by
  apply toRegularSection_injective
  exact toRegularSection_fromRegularSection (toRegularSection Q)

/-- The actual forward function is onto ALL analytic sections, without an image premise. -/
theorem toRegularSection_surjective : Function.Surjective toRegularSection := by
  intro s
  exact ⟨fromRegularSection s, toRegularSection_fromRegularSection s⟩
end Bolza.H0PrimitiveInverse

run_cmd do
  for n in [
      ``Bolza.H0PrimitiveInverse.coefficients,
      ``Bolza.H0PrimitiveInverse.extend_coefficients_on_target,
      ``Bolza.H0PrimitiveInverse.extend_coefficients_holomorphic,
      ``Bolza.H0PrimitiveInverse.extend_coefficients_covariance,
      ``Bolza.H0PrimitiveInverse.fromRegularSection,
      ``Bolza.H0PrimitiveInverse.eval_from_on_chart,
      ``Bolza.H0PrimitiveInverse.toRegularSection_fromRegularSection,
      ``Bolza.H0PrimitiveInverse.fromRegularSection_toRegularSection,
      ``Bolza.H0PrimitiveInverse.toRegularSection_surjective] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0PrimitiveInverse.coefficients
#print axioms Bolza.H0PrimitiveInverse.coefficients

#print Bolza.H0PrimitiveInverse.extend_coefficients_on_target
#print axioms Bolza.H0PrimitiveInverse.extend_coefficients_on_target

#print Bolza.H0PrimitiveInverse.extend_coefficients_holomorphic
#print axioms Bolza.H0PrimitiveInverse.extend_coefficients_holomorphic

#print Bolza.H0PrimitiveInverse.extend_coefficients_covariance
#print axioms Bolza.H0PrimitiveInverse.extend_coefficients_covariance

#print Bolza.H0PrimitiveInverse.fromRegularSection
#print axioms Bolza.H0PrimitiveInverse.fromRegularSection

#print Bolza.H0PrimitiveInverse.eval_from_on_chart
#print axioms Bolza.H0PrimitiveInverse.eval_from_on_chart

#print Bolza.H0PrimitiveInverse.toRegularSection_fromRegularSection
#print axioms Bolza.H0PrimitiveInverse.toRegularSection_fromRegularSection

#print Bolza.H0PrimitiveInverse.fromRegularSection_toRegularSection
#print axioms Bolza.H0PrimitiveInverse.fromRegularSection_toRegularSection

#print Bolza.H0PrimitiveInverse.toRegularSection_surjective
#print axioms Bolza.H0PrimitiveInverse.toRegularSection_surjective

