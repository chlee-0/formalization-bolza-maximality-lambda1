/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0RealHolomorphic
public import Bolza.H0PrimitiveInverse
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0RealHolomorphicInverse
open Bundle Topology
open scoped Bundle ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexRegularBundle H0RealTensorBundle H0RealHolomorphic
open H0PrimitiveGlobalRegularity H0PrimitiveInverse H0QuadraticSectionsPrepared
local notation "Ir" => 𝓘(ℝ, ℂ)
attribute [local instance] H0RealTensorBundle.canonicalCotAdd

/-- Total native model; geometry is asserted only on genuine sources. -/
def realModel (H : NativeRealSection) (i : Bool) (k : Kind) (p : Space) : RealTensorModel :=
  ((tensorTrivR i k) (TotalSpace.mk' RealTensorModel p (H p))).2

theorem realModel_apply (H : NativeRealSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (z w : ℂ) :
    realModel H i k p z w =
      H p ((LocalConformalFrame.coordinates i k p hp).symm z)
        ((LocalConformalFrame.coordinates i k p hp).symm w) := by
  rw [realModel, tensorTrivR_apply i k p hp,
    tangentTrivR_inverse i k p hp z, tangentTrivR_inverse i k p hp w]

theorem realModel_recover (H : NativeRealSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    recoverModel (realModel H i k p) = coefficientAtR H i k p := by
  unfold recoverModel coefficientAtR realModel
  rw [tensorTrivR_apply i k p hp, tensorTrivR_apply i k p hp]

theorem coefficientAtR_in_chart (H : NativeRealSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    let e := LocalConformalFrame.coordinates i k p hp
    coefficientAtR H i k p =
      (H p (e.symm 1) (e.symm 1) : ℂ) -
        Complex.I * (H p (e.symm 1) (e.symm Complex.I) : ℂ) := by
  dsimp only
  unfold coefficientAtR
  rw [tangentTrivR_inverse i k p hp 1, tangentTrivR_inverse i k p hp Complex.I]

/-- Pointwise reconstruction uses symmetry and trace, with no holomorphy premise. -/
theorem local_reconstruct (H : NativeRealSection)
    (hs : FiberSymmetric H) (ht : CoordinateTraceFree H)
    (i : Bool) (k : Kind) (p : Space) (hp : p ∈ (chart i k).source)
    (v w : TangentSpace Ir p) :
    H p v w = (coefficientAtR H i k p *
      LocalConformalFrame.coordinates i k p hp v *
      LocalConformalFrame.coordinates i k p hp w).re := by
  have hsM : ∀ z w : ℂ, realModel H i k p z w = realModel H i k p w z := by
    intro z w
    rw [realModel_apply H i k p hp, realModel_apply H i k p hp]
    exact hs p _ _
  have htM : realModel H i k p 1 1 +
      realModel H i k p Complex.I Complex.I = 0 := by
    rw [realModel_apply H i k p hp, realModel_apply H i k p hp]
    exact ht i k p hp
  calc
    _ = realModel H i k p (LocalConformalFrame.coordinates i k p hp v)
        (LocalConformalFrame.coordinates i k p hp w) := by
      rw [realModel_apply H i k p hp]
      simp only [ContinuousLinearEquiv.symm_apply_apply]
    _ = _ := by
      rw [model_reconstruct_apply _ hsM htM, realModel_recover H i k p hp]

/-- BOTH real matrix entries recover complex covariance; the multiplier is actual. -/
theorem coefficientAtR_overlap (H : NativeRealSection)
    (hs : FiberSymmetric H) (ht : CoordinateTraceFree H)
    (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    coefficientAtR H i k p = coefficientAtR H j l p *
      (FrameChange.multiplier i j k l p)^2 := by
  let e := LocalConformalFrame.coordinates i k p hp
  have hc (z : ℂ) : LocalConformalFrame.coordinates j l p hq (e.symm z) =
      FrameChange.multiplier i j k l p * z := by
    simpa only [e, ContinuousLinearEquiv.apply_symm_apply] using
      FrameChange.coordinates_change i j k l p hp hq (e.symm z)
  have h11 := local_reconstruct H hs ht j l p hq (e.symm 1) (e.symm 1)
  have h1i := local_reconstruct H hs ht j l p hq (e.symm 1) (e.symm Complex.I)
  rw [hc 1] at h11
  rw [hc 1, hc Complex.I] at h1i
  simp only [mul_one] at h11 h1i
  have hx : (coefficientAtR H j l p * FrameChange.multiplier i j k l p *
      (FrameChange.multiplier i j k l p * Complex.I)).re =
      -(coefficientAtR H j l p * (FrameChange.multiplier i j k l p)^2).im := by
    rw [show coefficientAtR H j l p * FrameChange.multiplier i j k l p *
        (FrameChange.multiplier i j k l p * Complex.I) =
        (coefficientAtR H j l p * (FrameChange.multiplier i j k l p)^2) * Complex.I by ring,
      Complex.mul_I_re]
  rw [hx] at h1i
  have hqi := coefficientAtR_in_chart H i k p hp
  dsimp only at hqi
  apply Complex.ext
  · rw [hqi]
    simpa only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, pow_two, mul_assoc] using h11
  · rw [hqi]
    simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add, zero_sub]
    change -(H p (e.symm 1) (e.symm Complex.I)) = _
    simpa only [Complex.mul_im, neg_neg] using (congrArg (fun t : ℝ => -t) h1i)

theorem parameterCoefficientR_covariance_at_point (H : RealHolomorphicSection)
    (i j : Bool) (k l : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (hq : p ∈ (chart j l).source) :
    parameterCoefficientR H.val i k (chart i k p) =
      parameterCoefficientR H.val j l (chart j l p) *
        (FrameChange.multiplier i j k l p)^2 := by
  simpa only [parameterCoefficientR, (chart i k).left_inv hp, (chart j l).left_inv hq]
    using coefficientAtR_overlap H.val H.property.1 H.property.2.1 i j k l p hp hq

def recoveredCoefficients (H : RealHolomorphicSection) :
    ∀ (i : Bool) (k : Kind), parameters k → ℂ :=
  fun i k w => parameterCoefficientR H.val i k w.val

theorem extend_recovered_on_target (H : RealHolomorphicSection) (i : Bool) (k : Kind)
    (w : ℂ) (hw : w ∈ (parameters k : Set ℂ)) :
    extend (recoveredCoefficients H) i k w = parameterCoefficientR H.val i k w := by
  classical
  simp only [extend, recoveredCoefficients]
  split_ifs with h <;> simp_all

theorem extend_recovered_holomorphic (H : RealHolomorphicSection) (i : Bool) (k : Kind) :
    DifferentiableOn ℂ (extend (recoveredCoefficients H) i k) (parameters k) := by
  apply (H.property.2.2 i k).congr
  intro w hw
  exact extend_recovered_on_target H i k w hw

theorem extend_recovered_covariance (H : RealHolomorphicSection)
    (i j : Bool) (k l : Kind) (w : ℂ)
    (hw : w ∈ ((chart i k).symm.trans (chart j l)).source) :
    extend (recoveredCoefficients H) j l (FrameChange.transition i j k l w) *
      deriv (FrameChange.transition i j k l) w ^ 2 = extend (recoveredCoefficients H) i k w := by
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
  rw [extend_recovered_on_target H j l _ hwj, extend_recovered_on_target H i k w hwi, ht]
  have h := parameterCoefficientR_covariance_at_point H i j k l p hp hq
  change parameterCoefficientR H.val i k (chart i k p) =
    parameterCoefficientR H.val j l (chart j l p) *
      deriv (FrameChange.transition i j k l) (chart i k p) ^ 2 at h
  rw [he] at h
  exact h.symm

/-- This constructor derives primitive covariance from the actual real field. -/
def primitive (H : RealHolomorphicSection) : QuadraticSection where
  coefficients := recoveredCoefficients H
  holomorphic := extend_recovered_holomorphic H
  covariance := extend_recovered_covariance H

theorem eval_primitive_on_chart (H : RealHolomorphicSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    eval (primitive H) i k (chart i k p) = coefficientAtR H.val i k p := by
  have hw : chart i k p ∈ (parameters k : Set ℂ) := by
    simpa only [chart_target] using (chart i k).map_source hp
  change extend (recoveredCoefficients H) i k (chart i k p) = coefficientAtR H.val i k p
  rw [extend_recovered_on_target H i k _ hw, parameterCoefficientR, (chart i k).left_inv hp]

def fromRealHolomorphic (H : RealHolomorphicSection) : RegularTensorSection :=
  toRegularSection (primitive H)

def toRealHolomorphic (s : RegularTensorSection) : RealHolomorphicSection :=
  ⟨toRealSection s, toRealSection_isRealHolomorphic s⟩

theorem toRealHolomorphic_fromRealHolomorphic (H : RealHolomorphicSection) :
    toRealHolomorphic (fromRealHolomorphic H) = H := by
  apply Subtype.ext
  apply DFunLike.ext
  intro p
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change toRealSection (toRegularSection (primitive H)) p v w = H.val p v w
  obtain ⟨i,k,hp⟩ := cover p
  rw [toRealSection_apply, H0Realification.realTensor_forward (primitive H) i k p hp]
  change (eval (primitive H) i k (chart i k p) *
    LocalConformalFrame.coordinates i k p hp v *
    LocalConformalFrame.coordinates i k p hp w).re = H.val p v w
  rw [eval_primitive_on_chart H i k p hp]
  exact (local_reconstruct H.val H.property.1 H.property.2.1 i k p hp v w).symm

theorem primitive_toRealHolomorphic (s : RegularTensorSection) :
    primitive (toRealHolomorphic s) = fromRegularSection s := by
  apply section_ext
  funext i k w
  change coefficientAtR (toRealSection s) i k ((chart i k).symm w.val) =
    coefficientAt s i k ((chart i k).symm w.val)
  apply coefficientAtR_toRealSection
  apply (chart i k).map_target
  rw [chart_target]
  exact w.property

theorem fromRealHolomorphic_toRealHolomorphic (s : RegularTensorSection) :
    fromRealHolomorphic (toRealHolomorphic s) = s := by
  unfold fromRealHolomorphic
  rw [primitive_toRealHolomorphic, toRegularSection_fromRegularSection]

theorem toRealHolomorphic_injective : Function.Injective toRealHolomorphic := by
  intro s t h
  have hh := congrArg fromRealHolomorphic h
  simpa only [fromRealHolomorphic_toRealHolomorphic] using hh

theorem toRealHolomorphic_surjective : Function.Surjective toRealHolomorphic := by
  intro H
  exact ⟨fromRealHolomorphic H, toRealHolomorphic_fromRealHolomorphic H⟩
end Bolza.H0RealHolomorphicInverse

run_cmd do
  for n in [
      ``Bolza.H0RealHolomorphicInverse.realModel,
      ``Bolza.H0RealHolomorphicInverse.realModel_apply,
      ``Bolza.H0RealHolomorphicInverse.realModel_recover,
      ``Bolza.H0RealHolomorphicInverse.coefficientAtR_in_chart,
      ``Bolza.H0RealHolomorphicInverse.local_reconstruct,
      ``Bolza.H0RealHolomorphicInverse.coefficientAtR_overlap,
      ``Bolza.H0RealHolomorphicInverse.parameterCoefficientR_covariance_at_point,
      ``Bolza.H0RealHolomorphicInverse.recoveredCoefficients,
      ``Bolza.H0RealHolomorphicInverse.extend_recovered_on_target,
      ``Bolza.H0RealHolomorphicInverse.extend_recovered_holomorphic,
      ``Bolza.H0RealHolomorphicInverse.extend_recovered_covariance,
      ``Bolza.H0RealHolomorphicInverse.primitive,
      ``Bolza.H0RealHolomorphicInverse.eval_primitive_on_chart,
      ``Bolza.H0RealHolomorphicInverse.fromRealHolomorphic,
      ``Bolza.H0RealHolomorphicInverse.toRealHolomorphic,
      ``Bolza.H0RealHolomorphicInverse.toRealHolomorphic_fromRealHolomorphic,
      ``Bolza.H0RealHolomorphicInverse.primitive_toRealHolomorphic,
      ``Bolza.H0RealHolomorphicInverse.fromRealHolomorphic_toRealHolomorphic,
      ``Bolza.H0RealHolomorphicInverse.toRealHolomorphic_injective,
      ``Bolza.H0RealHolomorphicInverse.toRealHolomorphic_surjective] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0RealHolomorphicInverse.realModel
#print axioms Bolza.H0RealHolomorphicInverse.realModel

#print Bolza.H0RealHolomorphicInverse.realModel_apply
#print axioms Bolza.H0RealHolomorphicInverse.realModel_apply

#print Bolza.H0RealHolomorphicInverse.realModel_recover
#print axioms Bolza.H0RealHolomorphicInverse.realModel_recover

#print Bolza.H0RealHolomorphicInverse.coefficientAtR_in_chart
#print axioms Bolza.H0RealHolomorphicInverse.coefficientAtR_in_chart

#print Bolza.H0RealHolomorphicInverse.local_reconstruct
#print axioms Bolza.H0RealHolomorphicInverse.local_reconstruct

#print Bolza.H0RealHolomorphicInverse.coefficientAtR_overlap
#print axioms Bolza.H0RealHolomorphicInverse.coefficientAtR_overlap

#print Bolza.H0RealHolomorphicInverse.parameterCoefficientR_covariance_at_point
#print axioms Bolza.H0RealHolomorphicInverse.parameterCoefficientR_covariance_at_point

#print Bolza.H0RealHolomorphicInverse.recoveredCoefficients
#print axioms Bolza.H0RealHolomorphicInverse.recoveredCoefficients

#print Bolza.H0RealHolomorphicInverse.extend_recovered_on_target
#print axioms Bolza.H0RealHolomorphicInverse.extend_recovered_on_target

#print Bolza.H0RealHolomorphicInverse.extend_recovered_holomorphic
#print axioms Bolza.H0RealHolomorphicInverse.extend_recovered_holomorphic

#print Bolza.H0RealHolomorphicInverse.extend_recovered_covariance
#print axioms Bolza.H0RealHolomorphicInverse.extend_recovered_covariance

#print Bolza.H0RealHolomorphicInverse.primitive
#print axioms Bolza.H0RealHolomorphicInverse.primitive

#print Bolza.H0RealHolomorphicInverse.eval_primitive_on_chart
#print axioms Bolza.H0RealHolomorphicInverse.eval_primitive_on_chart

#print Bolza.H0RealHolomorphicInverse.fromRealHolomorphic
#print axioms Bolza.H0RealHolomorphicInverse.fromRealHolomorphic

#print Bolza.H0RealHolomorphicInverse.toRealHolomorphic
#print axioms Bolza.H0RealHolomorphicInverse.toRealHolomorphic

#print Bolza.H0RealHolomorphicInverse.toRealHolomorphic_fromRealHolomorphic
#print axioms Bolza.H0RealHolomorphicInverse.toRealHolomorphic_fromRealHolomorphic

#print Bolza.H0RealHolomorphicInverse.primitive_toRealHolomorphic
#print axioms Bolza.H0RealHolomorphicInverse.primitive_toRealHolomorphic

#print Bolza.H0RealHolomorphicInverse.fromRealHolomorphic_toRealHolomorphic
#print axioms Bolza.H0RealHolomorphicInverse.fromRealHolomorphic_toRealHolomorphic

#print Bolza.H0RealHolomorphicInverse.toRealHolomorphic_injective
#print axioms Bolza.H0RealHolomorphicInverse.toRealHolomorphic_injective

#print Bolza.H0RealHolomorphicInverse.toRealHolomorphic_surjective
#print axioms Bolza.H0RealHolomorphicInverse.toRealHolomorphic_surjective

