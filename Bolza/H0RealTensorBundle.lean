/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module
public import Bolza.H0Realification
public import Mathlib.Analysis.Normed.Operator.Mul
@[expose] public section
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Bolza.H0RealTensorBundle
open Bundle Topology
open scoped Bundle ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexRegularBundle H0Realification
local notation "Ir" => 𝓘(ℝ, ℂ)

abbrev RealTensorFiber (p : Space) :=
  TangentSpace Ir p →L[ℝ] (TangentSpace Ir p →L[ℝ] ℝ)

abbrev RealTensorModel := ℂ →L[ℝ] (ℂ →L[ℝ] ℝ)

local instance canonicalCotAdd : ∀ x : Space,
    ContinuousAdd (TangentSpace Ir x →L[ℝ] ℝ) :=
  fun x => (ContinuousLinearMap.isTopologicalAddGroup
    (E := TangentSpace Ir x) (F := ℝ) (σ := RingHom.id ℝ)).toContinuousAdd

theorem tangent_regular :
    ContMDiffVectorBundle ∞ ℂ (TangentSpace Ir : Space → Type) Ir := inferInstance

theorem line_regular :
    ContMDiffVectorBundle ∞ ℝ (Bundle.Trivial Space ℝ) Ir := inferInstance

theorem cotangent_regular :
    ContMDiffVectorBundle ∞ (ℂ →L[ℝ] ℝ)
      (fun p : Space => TangentSpace Ir p →L[ℝ] ℝ) Ir := inferInstance

theorem tensor_regular :
    ContMDiffVectorBundle ∞ RealTensorModel RealTensorFiber Ir := inferInstance

/-- A fixed continuous REAL-linear map retains both coefficient components. -/
def modelLift : ℂ →L[ℝ] RealTensorModel :=
  let m : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ) := ContinuousLinearMap.mul ℝ ℂ
  let r : (ℂ →L[ℝ] ℂ) →L[ℝ] (ℂ →L[ℝ] ℝ) :=
    ContinuousLinearMap.compL ℝ ℂ ℂ ℝ Complex.reCLM
  let t : ℂ →L[ℝ] (ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)) :=
    (ContinuousLinearMap.compL ℝ ℂ ℂ (ℂ →L[ℝ] ℂ) m).comp m
  (ContinuousLinearMap.compL ℝ ℂ (ℂ →L[ℝ] ℂ) (ℂ →L[ℝ] ℝ) r).comp t

theorem modelLift_apply (q z w : ℂ) : modelLift q z w = (q * z * w).re := rfl

/-- Continuous fiber maps are built explicitly from actual chart coordinates. -/
def localContinuousTensor (s : RegularTensorSection) (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) : RealTensorFiber p :=
  let u : TangentSpace Ir p →L[ℝ] ℂ :=
    (LocalConformalFrame.coordinates i k p hp).toContinuousLinearMap
  let post : (ℂ →L[ℝ] ℝ) →L[ℝ] (TangentSpace Ir p →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (TangentSpace Ir p) ℂ ℝ).flip u
  post.comp ((modelLift (coefficientAt s i k p)).comp u)

theorem localContinuousTensor_apply (s : RegularTensorSection) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) (v w : TangentSpace Ir p) :
    localContinuousTensor s i k p hp v w = realTensor s p v w := by
  change (coefficientAt s i k p * LocalConformalFrame.coordinates i k p hp v *
    LocalConformalFrame.coordinates i k p hp w).re = _
  exact (realTensor_in_chart s i k p hp v w).symm

/-- Actual coverage supplies a continuous bilinear map in each actual fiber. -/
def continuousTensor (s : RegularTensorSection) (p : Space) : RealTensorFiber p :=
  localContinuousTensor s (Classical.choose (cover p))
    (Classical.choose (Classical.choose_spec (cover p))) p
    (Classical.choose_spec (Classical.choose_spec (cover p)))

theorem continuousTensor_apply (s : RegularTensorSection) (p : Space)
    (v w : TangentSpace Ir p) : continuousTensor s p v w = realTensor s p v w := by
  exact localContinuousTensor_apply s _ _ p _ v w

theorem continuousTensor_eq_local (s : RegularTensorSection) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) :
    continuousTensor s p = localContinuousTensor s i k p hp := by
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  rw [continuousTensor_apply, localContinuousTensor_apply]

end Bolza.H0RealTensorBundle

namespace Bolza.H0RealTensorBundle
open Bundle Topology
open scoped Bundle ContDiff Manifold
open GluedCurve CurveAtlas H0ComplexRegularBundle H0Realification
local notation "Ir" => 𝓘(ℝ, ℂ)

attribute [local instance] canonicalCotAdd

/-- The actual REAL tangent-core chart trivialization. -/
def tangentTrivR (i : Bool) (k : Kind) :
    Trivialization ℂ (π ℂ (TangentSpace Ir : Space → Type)) :=
  (tangentBundleCore Ir Space).localTriv ⟨chart i k, chart_mem i k⟩

instance tangentTrivR_mem (i : Bool) (k : Kind) :
    MemTrivializationAtlas (tangentTrivR i k) where
  out := ⟨⟨chart i k, chart_mem i k⟩, rfl⟩

theorem tangentTrivR_baseSet (i : Bool) (k : Kind) :
    (tangentTrivR i k).baseSet = (chart i k).source := rfl

theorem tangentTrivR_coordinates (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) :
    (tangentTrivR i k).continuousLinearMapAt ℝ p =
      (LocalConformalFrame.coordinates i k p hp).toContinuousLinearMap := by
  have hm := (mdifferentiable_of_mem_atlas (I := Ir) (chart_mem i k)).mdifferentiableAt hp
  unfold tangentTrivR
  rw [(tangentBundleCore Ir Space).localTriv_continuousLinearMapAt hp]
  change _ = mfderiv Ir Ir (chart i k) p
  simp only [tangentBundleCore_indexAt, tangentBundleCore_coordChange,
    mfderiv, hm, mfld_simps, ite_true] <;>
    (apply ContinuousLinearMap.ext; intro v; rfl)

theorem tangentTrivR_inverse (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (z : ℂ) :
    (tangentTrivR i k).symmL ℝ p z = (LocalConformalFrame.coordinates i k p hp).symm z := by
  apply (LocalConformalFrame.coordinates i k p hp).injective
  have h := Bundle.Trivialization.continuousLinearMapAt_symmL (R := ℝ)
    (tangentTrivR i k) hp z
  rw [tangentTrivR_coordinates i k p hp] at h
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply] using h

/-- Use the canonical REAL trivial line and both induced native Hom bundles. -/
def lineTrivR : Trivialization ℝ (π ℝ (Bundle.Trivial Space ℝ)) :=
  Bundle.Trivial.trivialization Space ℝ

instance lineTrivR_mem : MemTrivializationAtlas lineTrivR where
  out := by
    change lineTrivR ∈ ({lineTrivR} : Set _)
    exact Set.mem_singleton _

theorem lineTrivR_baseSet : lineTrivR.baseSet = (Set.univ : Set Space) := rfl

def cotangentTrivR (i : Bool) (k : Kind) :
    Trivialization (ℂ →L[ℝ] ℝ) (π (ℂ →L[ℝ] ℝ)
      (fun p : Space => TangentSpace Ir p →L[ℝ] ℝ)) :=
  (tangentTrivR i k).continuousLinearMap (RingHom.id ℝ) lineTrivR

instance cotangentTrivR_mem (i : Bool) (k : Kind) :
    MemTrivializationAtlas (cotangentTrivR i k) := by
  unfold cotangentTrivR
  infer_instance

theorem cotangentTrivR_baseSet (i : Bool) (k : Kind) :
    (cotangentTrivR i k).baseSet = (chart i k).source := by
  simp only [cotangentTrivR, Bundle.Trivialization.baseSet_continuousLinearMap,
    tangentTrivR_baseSet, lineTrivR_baseSet, Set.inter_univ]

def tensorTrivR (i : Bool) (k : Kind) :
    Trivialization RealTensorModel (π RealTensorModel RealTensorFiber) :=
  (tangentTrivR i k).continuousLinearMap (RingHom.id ℝ) (cotangentTrivR i k)

instance tensorTrivR_mem (i : Bool) (k : Kind) :
    MemTrivializationAtlas (tensorTrivR i k) := by
  unfold tensorTrivR
  infer_instance

theorem tensorTrivR_baseSet (i : Bool) (k : Kind) :
    (tensorTrivR i k).baseSet = (chart i k).source := by
  simp only [tensorTrivR, Bundle.Trivialization.baseSet_continuousLinearMap,
    tangentTrivR_baseSet, cotangentTrivR_baseSet, Set.inter_self]

theorem tensorTrivR_apply (i : Bool) (k : Kind) (p : Space)
    (hp : p ∈ (chart i k).source) (φ : RealTensorFiber p) (z w : ℂ) :
    ((tensorTrivR i k) (TotalSpace.mk' RealTensorModel p φ)).2 z w =
      φ ((tangentTrivR i k).symmL ℝ p z) ((tangentTrivR i k).symmL ℝ p w) := by
  have hm : p ∈ (cotangentTrivR i k).baseSet := by
    rw [cotangentTrivR_baseSet]
    exact hp
  unfold tensorTrivR
  rw [Bundle.Trivialization.continuousLinearMap_apply]
  change ((cotangentTrivR i k).continuousLinearMapAt ℝ p
      (φ ((tangentTrivR i k).symmL ℝ p z))) w = _
  rw [Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
    (R := ℝ) (cotangentTrivR i k) hm]
  unfold cotangentTrivR
  rw [Bundle.Trivialization.continuousLinearMap_apply]
  change lineTrivR.continuousLinearMapAt ℝ p
      (φ ((tangentTrivR i k).symmL ℝ p z) ((tangentTrivR i k).symmL ℝ p w)) = _
  rw [show lineTrivR.continuousLinearMapAt ℝ p = ContinuousLinearMap.id ℝ ℝ from
    Bundle.Trivial.continuousLinearMapAt_trivialization ℝ Space ℝ p]
  rfl

/-- Equality of WHOLE real model fibers, not only evaluation on 1. -/
theorem tensorTrivR_coordinate_eq (s : RegularTensorSection) (i : Bool) (k : Kind)
    (p : Space) (hp : p ∈ (chart i k).source) :
    ((tensorTrivR i k) (TotalSpace.mk' RealTensorModel p (continuousTensor s p))).2 =
      modelLift (coefficientAt s i k p) := by
  apply ContinuousLinearMap.ext
  intro z
  apply ContinuousLinearMap.ext
  intro w
  rw [tensorTrivR_apply i k p hp, continuousTensor_apply,
    tangentTrivR_inverse i k p hp z, tangentTrivR_inverse i k p hp w,
    realTensor_in_chart s i k p hp, modelLift_apply]
  simp only [ContinuousLinearEquiv.apply_symm_apply]

/-- Restrict the actual analytic inverse-chart coefficient to REAL scalars. -/
theorem coefficientAt_real_regular_on (s : RegularTensorSection) (i : Bool) (k : Kind) :
    ContMDiffOn Ir Ir ∞ (coefficientAt s i k) (chart i k).source := by
  have hcC : ContDiffOn ℂ ω
      (H0RegularSectionCoefficients.parameterCoefficient s i k) (parameters k) :=
    (H0RegularSectionCoefficients.parameterCoefficient_regular_on s i k).contDiffOn
  have hc : ContDiffOn ℝ ∞
      (H0RegularSectionCoefficients.parameterCoefficient s i k) (parameters k) :=
    (hcC.restrict_scalars ℝ).of_le le_top
  have hh : ContMDiffOn Ir Ir ∞ (chart i k) (chart i k).source :=
    contMDiffOn_of_mem_maximalAtlas (I := Ir) (n := ∞)
      (StructureGroupoid.subset_maximalAtlas _ (chart_mem i k))
  have h := hc.contMDiffOn.comp hh (fun p hp => by
    simpa only [chart_target, Set.mem_preimage] using (chart i k).map_source hp)
  apply h.congr
  intro p hp
  simp only [Function.comp_def, H0RegularSectionCoefficients.parameterCoefficient,
    (chart i k).left_inv hp]

/-- Base-point smoothness is proved in actual native real tensor trivializations. -/
theorem continuousTensor_regular (s : RegularTensorSection) :
    ContMDiff Ir ((Ir).prod 𝓘(ℝ, RealTensorModel)) ∞
      (fun p : Space => TotalSpace.mk' RealTensorModel p (continuousTensor s p)) := by
  letI tensorTop : ∀ p : Space, IsTopologicalAddGroup (RealTensorFiber p) :=
    fun p => ContinuousLinearMap.isTopologicalAddGroup
      (E := TangentSpace Ir p) (F := TangentSpace Ir p →L[ℝ] ℝ) (σ := RingHom.id ℝ)
  letI tensorAdd : ∀ p : Space, ContinuousAdd (RealTensorFiber p) :=
    fun p => (tensorTop p).toContinuousAdd
  letI tensorModule : ∀ p : Space, Module ℝ (RealTensorFiber p) :=
    fun p => ContinuousLinearMap.module
  letI tensorReg : ContMDiffVectorBundle ∞ RealTensorModel RealTensorFiber Ir := tensor_regular
  intro p
  obtain ⟨i, k, hp⟩ := cover p
  have hb : p ∈ (tensorTrivR i k).baseSet := by
    rw [tensorTrivR_baseSet]
    exact hp
  apply (Bundle.Trivialization.contMDiffAt_section_iff
    (IB := Ir) (F := RealTensorModel) (E := RealTensorFiber) (n := ∞)
    (s := continuousTensor s) (tensorTrivR i k) hb).mpr
  have hc := (coefficientAt_real_regular_on s i k).contMDiffAt
    ((chart i k).open_source.mem_nhds hp)
  have hm := (ContinuousLinearMap.contMDiffAt (𝕜 := ℝ) (E := ℂ)
    (F := RealTensorModel) (n := ∞) modelLift).comp p hc
  apply hm.congr_of_eventuallyEq
  filter_upwards [(chart i k).open_source.mem_nhds hp] with y hy
  exact tensorTrivR_coordinate_eq s i k y hy

/-- This candidate bundles the already pointwise realification on the actual real base. -/
def toRealSection (s : RegularTensorSection) :
    ContMDiffSection Ir RealTensorModel ∞ RealTensorFiber where
  toFun := continuousTensor s
  contMDiff_toFun := continuousTensor_regular s

theorem toRealSection_apply (s : RegularTensorSection) (p : Space)
    (v w : TangentSpace Ir p) : toRealSection s p v w = realTensor s p v w := by
  exact continuousTensor_apply s p v w

end Bolza.H0RealTensorBundle

run_cmd do
  for n in [
      ``Bolza.H0RealTensorBundle.RealTensorFiber,
      ``Bolza.H0RealTensorBundle.RealTensorModel,
      ``Bolza.H0RealTensorBundle.tangent_regular,
      ``Bolza.H0RealTensorBundle.line_regular,
      ``Bolza.H0RealTensorBundle.cotangent_regular,
      ``Bolza.H0RealTensorBundle.tensor_regular,
      ``Bolza.H0RealTensorBundle.modelLift,
      ``Bolza.H0RealTensorBundle.modelLift_apply,
      ``Bolza.H0RealTensorBundle.localContinuousTensor,
      ``Bolza.H0RealTensorBundle.localContinuousTensor_apply,
      ``Bolza.H0RealTensorBundle.continuousTensor,
      ``Bolza.H0RealTensorBundle.continuousTensor_apply,
      ``Bolza.H0RealTensorBundle.continuousTensor_eq_local,
      ``Bolza.H0RealTensorBundle.tangentTrivR,
      ``Bolza.H0RealTensorBundle.tangentTrivR_mem,
      ``Bolza.H0RealTensorBundle.tangentTrivR_baseSet,
      ``Bolza.H0RealTensorBundle.tangentTrivR_coordinates,
      ``Bolza.H0RealTensorBundle.tangentTrivR_inverse,
      ``Bolza.H0RealTensorBundle.lineTrivR,
      ``Bolza.H0RealTensorBundle.lineTrivR_mem,
      ``Bolza.H0RealTensorBundle.lineTrivR_baseSet,
      ``Bolza.H0RealTensorBundle.cotangentTrivR,
      ``Bolza.H0RealTensorBundle.cotangentTrivR_mem,
      ``Bolza.H0RealTensorBundle.cotangentTrivR_baseSet,
      ``Bolza.H0RealTensorBundle.tensorTrivR,
      ``Bolza.H0RealTensorBundle.tensorTrivR_mem,
      ``Bolza.H0RealTensorBundle.tensorTrivR_baseSet,
      ``Bolza.H0RealTensorBundle.tensorTrivR_apply,
      ``Bolza.H0RealTensorBundle.tensorTrivR_coordinate_eq,
      ``Bolza.H0RealTensorBundle.coefficientAt_real_regular_on,
      ``Bolza.H0RealTensorBundle.continuousTensor_regular,
      ``Bolza.H0RealTensorBundle.toRealSection,
      ``Bolza.H0RealTensorBundle.toRealSection_apply,
      ``Bolza.H0RealTensorBundle.canonicalCotAdd] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in type"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in body"

#print Bolza.H0RealTensorBundle.RealTensorFiber
#print axioms Bolza.H0RealTensorBundle.RealTensorFiber

#print Bolza.H0RealTensorBundle.RealTensorModel
#print axioms Bolza.H0RealTensorBundle.RealTensorModel

#print Bolza.H0RealTensorBundle.tangent_regular
#print axioms Bolza.H0RealTensorBundle.tangent_regular

#print Bolza.H0RealTensorBundle.line_regular
#print axioms Bolza.H0RealTensorBundle.line_regular

#print Bolza.H0RealTensorBundle.cotangent_regular
#print axioms Bolza.H0RealTensorBundle.cotangent_regular

#print Bolza.H0RealTensorBundle.tensor_regular
#print axioms Bolza.H0RealTensorBundle.tensor_regular

#print Bolza.H0RealTensorBundle.modelLift
#print axioms Bolza.H0RealTensorBundle.modelLift

#print Bolza.H0RealTensorBundle.modelLift_apply
#print axioms Bolza.H0RealTensorBundle.modelLift_apply

#print Bolza.H0RealTensorBundle.localContinuousTensor
#print axioms Bolza.H0RealTensorBundle.localContinuousTensor

#print Bolza.H0RealTensorBundle.localContinuousTensor_apply
#print axioms Bolza.H0RealTensorBundle.localContinuousTensor_apply

#print Bolza.H0RealTensorBundle.continuousTensor
#print axioms Bolza.H0RealTensorBundle.continuousTensor

#print Bolza.H0RealTensorBundle.continuousTensor_apply
#print axioms Bolza.H0RealTensorBundle.continuousTensor_apply

#print Bolza.H0RealTensorBundle.continuousTensor_eq_local
#print axioms Bolza.H0RealTensorBundle.continuousTensor_eq_local

#print Bolza.H0RealTensorBundle.tangentTrivR
#print axioms Bolza.H0RealTensorBundle.tangentTrivR

#print Bolza.H0RealTensorBundle.tangentTrivR_mem
#print axioms Bolza.H0RealTensorBundle.tangentTrivR_mem

#print Bolza.H0RealTensorBundle.tangentTrivR_baseSet
#print axioms Bolza.H0RealTensorBundle.tangentTrivR_baseSet

#print Bolza.H0RealTensorBundle.tangentTrivR_coordinates
#print axioms Bolza.H0RealTensorBundle.tangentTrivR_coordinates

#print Bolza.H0RealTensorBundle.tangentTrivR_inverse
#print axioms Bolza.H0RealTensorBundle.tangentTrivR_inverse

#print Bolza.H0RealTensorBundle.lineTrivR
#print axioms Bolza.H0RealTensorBundle.lineTrivR

#print Bolza.H0RealTensorBundle.lineTrivR_mem
#print axioms Bolza.H0RealTensorBundle.lineTrivR_mem

#print Bolza.H0RealTensorBundle.lineTrivR_baseSet
#print axioms Bolza.H0RealTensorBundle.lineTrivR_baseSet

#print Bolza.H0RealTensorBundle.cotangentTrivR
#print axioms Bolza.H0RealTensorBundle.cotangentTrivR

#print Bolza.H0RealTensorBundle.cotangentTrivR_mem
#print axioms Bolza.H0RealTensorBundle.cotangentTrivR_mem

#print Bolza.H0RealTensorBundle.cotangentTrivR_baseSet
#print axioms Bolza.H0RealTensorBundle.cotangentTrivR_baseSet

#print Bolza.H0RealTensorBundle.tensorTrivR
#print axioms Bolza.H0RealTensorBundle.tensorTrivR

#print Bolza.H0RealTensorBundle.tensorTrivR_mem
#print axioms Bolza.H0RealTensorBundle.tensorTrivR_mem

#print Bolza.H0RealTensorBundle.tensorTrivR_baseSet
#print axioms Bolza.H0RealTensorBundle.tensorTrivR_baseSet

#print Bolza.H0RealTensorBundle.tensorTrivR_apply
#print axioms Bolza.H0RealTensorBundle.tensorTrivR_apply

#print Bolza.H0RealTensorBundle.tensorTrivR_coordinate_eq
#print axioms Bolza.H0RealTensorBundle.tensorTrivR_coordinate_eq

#print Bolza.H0RealTensorBundle.coefficientAt_real_regular_on
#print axioms Bolza.H0RealTensorBundle.coefficientAt_real_regular_on

#print Bolza.H0RealTensorBundle.continuousTensor_regular
#print axioms Bolza.H0RealTensorBundle.continuousTensor_regular

#print Bolza.H0RealTensorBundle.toRealSection
#print axioms Bolza.H0RealTensorBundle.toRealSection

#print Bolza.H0RealTensorBundle.toRealSection_apply
#print axioms Bolza.H0RealTensorBundle.toRealSection_apply

#print Bolza.H0RealTensorBundle.canonicalCotAdd
#print axioms Bolza.H0RealTensorBundle.canonicalCotAdd

