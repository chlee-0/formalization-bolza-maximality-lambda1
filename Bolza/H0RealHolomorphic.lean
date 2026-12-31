/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0RealTensorBundle
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0RealHolomorphic
open Bundle Topology
open scoped Bundle ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexRegularBundle H0Realification H0RealTensorBundle
local notation "Ir" => 𝓘(ℝ, ℂ)
attribute [local instance] H0RealTensorBundle.canonicalCotAdd

/-- Ambient native smooth real two-Hom sections on the actual real base. -/
abbrev NativeRealSection := ContMDiffSection Ir RealTensorModel ∞ RealTensorFiber

/-- Both matrix entries determine the complex coefficient, with the minus sign. -/
def recoverModel (H : RealTensorModel) : ℂ :=
  (H 1 1 : ℂ) - Complex.I * (H 1 Complex.I : ℂ)

theorem recoverModel_re (H : RealTensorModel) : (recoverModel H).re = H 1 1 := by
  simp [recoverModel]

theorem recoverModel_im (H : RealTensorModel) : (recoverModel H).im = -(H 1 Complex.I) := by
  simp [recoverModel]

theorem model_decompose (z : ℂ) : z = z.re • (1 : ℂ) + z.im • Complex.I := by
  simpa only [Complex.real_smul, mul_one] using (Complex.re_add_im z).symm

/-- Real holomorphic data on the native model. -/
theorem model_reconstruct_apply (H : RealTensorModel)
    (hs : ∀ z w : ℂ, H z w = H w z)
    (ht : H 1 1 + H Complex.I Complex.I = 0) (z w : ℂ) :
    H z w = (recoverModel H * z * w).re := by
  have hii : H Complex.I Complex.I = -(H 1 1) := by linarith
  have he : H z w =
      z.re * (w.re * H 1 1 + w.im * H 1 Complex.I) +
      z.im * (w.re * H Complex.I 1 + w.im * H Complex.I Complex.I) := by
    conv_lhs => rw [model_decompose z, model_decompose w]
    simp only [map_add, map_smul, IsAddApply.add_apply,
      IsSMulApply.smul_apply, smul_eq_mul]
    ring
  rw [he, hs Complex.I 1, hii]
  simp only [Complex.mul_re, Complex.mul_im, recoverModel_re, recoverModel_im]
  ring

theorem model_reconstruct (H : RealTensorModel)
    (hs : ∀ z w : ℂ, H z w = H w z)
    (ht : H 1 1 + H Complex.I Complex.I = 0) :
    H = modelLift (recoverModel H) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ContinuousLinearMap.ext
  intro w
  rw [model_reconstruct_apply H hs ht, modelLift_apply]

/-- A total native coefficient; geometric assertions use genuine chart sources. -/
def coefficientAtR (H : NativeRealSection) (i : Bool) (k : Kind) (p : Space) : ℂ :=
  (H p ((tangentTrivR i k).symmL ℝ p 1)
    ((tangentTrivR i k).symmL ℝ p 1) : ℂ) -
  Complex.I * (H p ((tangentTrivR i k).symmL ℝ p 1)
    ((tangentTrivR i k).symmL ℝ p Complex.I) : ℂ)

def parameterCoefficientR (H : NativeRealSection) (i : Bool) (k : Kind) (w : ℂ) : ℂ :=
  coefficientAtR H i k ((chart i k).symm w)

def FiberSymmetric (H : NativeRealSection) : Prop :=
  ∀ (p : Space) (v w : TangentSpace Ir p), H p v w = H p w v

/-- Coordinate trace on actual inverse units; no physical metric is assumed. -/
def CoordinateTraceFree (H : NativeRealSection) : Prop :=
  ∀ (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source),
    let e := LocalConformalFrame.coordinates i k p hp
    H p (e.symm 1) (e.symm 1) + H p (e.symm Complex.I) (e.symm Complex.I) = 0

/-- No covariance, image or desired-existence field is included. -/
def IsRealHolomorphic (H : NativeRealSection) : Prop :=
  FiberSymmetric H ∧ CoordinateTraceFree H ∧
    ∀ (i : Bool) (k : Kind), DifferentiableOn ℂ (parameterCoefficientR H i k) (parameters k)

abbrev RealHolomorphicSection := {H : NativeRealSection // IsRealHolomorphic H}

theorem coefficientAtR_toRealSection (s : RegularTensorSection) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) :
    coefficientAtR (toRealSection s) i k p = coefficientAt s i k p := by
  unfold coefficientAtR
  rw [tangentTrivR_inverse i k p hp 1, tangentTrivR_inverse i k p hp Complex.I]
  simp only [toRealSection_apply]
  have h := realTensor_unit_matrix s i k p hp
  dsimp only at h
  rw [h.1, h.2.1]
  apply Complex.ext <;> simp

theorem toRealSection_fiberSymmetric (s : RegularTensorSection) :
    FiberSymmetric (toRealSection s) := by
  intro p v w
  simp only [toRealSection_apply]
  exact realTensor_symmetric s p v w

theorem toRealSection_coordinateTraceFree (s : RegularTensorSection) :
    CoordinateTraceFree (toRealSection s) := by
  intro i k p hp
  dsimp only
  simp only [toRealSection_apply]
  have h := realTensor_unit_matrix s i k p hp
  dsimp only at h
  rw [h.1, h.2.2]
  simp

theorem parameterCoefficientR_toRealSection_holomorphic
    (s : RegularTensorSection) (i : Bool) (k : Kind) :
    DifferentiableOn ℂ (parameterCoefficientR (toRealSection s) i k) (parameters k) := by
  apply (H0RegularSectionCoefficients.parameterCoefficient_holomorphic s i k).congr
  intro w hw
  have hp : (chart i k).symm w ∈ (chart i k).source := (chart i k).map_target (by
    simpa only [chart_target] using hw)
  exact coefficientAtR_toRealSection s i k ((chart i k).symm w) hp

theorem toRealSection_isRealHolomorphic (s : RegularTensorSection) :
    IsRealHolomorphic (toRealSection s) := by
  exact ⟨toRealSection_fiberSymmetric s, toRealSection_coordinateTraceFree s,
    parameterCoefficientR_toRealSection_holomorphic s⟩

end Bolza.H0RealHolomorphic

run_cmd do
  for n in [
      ``Bolza.H0RealHolomorphic.NativeRealSection,
      ``Bolza.H0RealHolomorphic.recoverModel,
      ``Bolza.H0RealHolomorphic.recoverModel_re,
      ``Bolza.H0RealHolomorphic.recoverModel_im,
      ``Bolza.H0RealHolomorphic.model_decompose,
      ``Bolza.H0RealHolomorphic.model_reconstruct_apply,
      ``Bolza.H0RealHolomorphic.model_reconstruct,
      ``Bolza.H0RealHolomorphic.coefficientAtR,
      ``Bolza.H0RealHolomorphic.parameterCoefficientR,
      ``Bolza.H0RealHolomorphic.FiberSymmetric,
      ``Bolza.H0RealHolomorphic.CoordinateTraceFree,
      ``Bolza.H0RealHolomorphic.IsRealHolomorphic,
      ``Bolza.H0RealHolomorphic.RealHolomorphicSection,
      ``Bolza.H0RealHolomorphic.coefficientAtR_toRealSection,
      ``Bolza.H0RealHolomorphic.toRealSection_fiberSymmetric,
      ``Bolza.H0RealHolomorphic.toRealSection_coordinateTraceFree,
      ``Bolza.H0RealHolomorphic.parameterCoefficientR_toRealSection_holomorphic,
      ``Bolza.H0RealHolomorphic.toRealSection_isRealHolomorphic] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0RealHolomorphic.NativeRealSection
#print axioms Bolza.H0RealHolomorphic.NativeRealSection

#print Bolza.H0RealHolomorphic.recoverModel
#print axioms Bolza.H0RealHolomorphic.recoverModel

#print Bolza.H0RealHolomorphic.recoverModel_re
#print axioms Bolza.H0RealHolomorphic.recoverModel_re

#print Bolza.H0RealHolomorphic.recoverModel_im
#print axioms Bolza.H0RealHolomorphic.recoverModel_im

#print Bolza.H0RealHolomorphic.model_decompose
#print axioms Bolza.H0RealHolomorphic.model_decompose

#print Bolza.H0RealHolomorphic.model_reconstruct_apply
#print axioms Bolza.H0RealHolomorphic.model_reconstruct_apply

#print Bolza.H0RealHolomorphic.model_reconstruct
#print axioms Bolza.H0RealHolomorphic.model_reconstruct

#print Bolza.H0RealHolomorphic.coefficientAtR
#print axioms Bolza.H0RealHolomorphic.coefficientAtR

#print Bolza.H0RealHolomorphic.parameterCoefficientR
#print axioms Bolza.H0RealHolomorphic.parameterCoefficientR

#print Bolza.H0RealHolomorphic.FiberSymmetric
#print axioms Bolza.H0RealHolomorphic.FiberSymmetric

#print Bolza.H0RealHolomorphic.CoordinateTraceFree
#print axioms Bolza.H0RealHolomorphic.CoordinateTraceFree

#print Bolza.H0RealHolomorphic.IsRealHolomorphic
#print axioms Bolza.H0RealHolomorphic.IsRealHolomorphic

#print Bolza.H0RealHolomorphic.RealHolomorphicSection
#print axioms Bolza.H0RealHolomorphic.RealHolomorphicSection

#print Bolza.H0RealHolomorphic.coefficientAtR_toRealSection
#print axioms Bolza.H0RealHolomorphic.coefficientAtR_toRealSection

#print Bolza.H0RealHolomorphic.toRealSection_fiberSymmetric
#print axioms Bolza.H0RealHolomorphic.toRealSection_fiberSymmetric

#print Bolza.H0RealHolomorphic.toRealSection_coordinateTraceFree
#print axioms Bolza.H0RealHolomorphic.toRealSection_coordinateTraceFree

#print Bolza.H0RealHolomorphic.parameterCoefficientR_toRealSection_holomorphic
#print axioms Bolza.H0RealHolomorphic.parameterCoefficientR_toRealSection_holomorphic

#print Bolza.H0RealHolomorphic.toRealSection_isRealHolomorphic
#print axioms Bolza.H0RealHolomorphic.toRealSection_isRealHolomorphic

