/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.NativeMemberCover
public import Bolza.WPNativeComplexCover
public import Bolza.WPNativePlanarBeltramiRepresentatives

@[expose] public section
noncomputable section

namespace Bolza.NativeMemberCoverBers

open Bundle Complex GluedCurve ThinPartFermi WPNativeBolzaEvaluation
open scoped ContDiff Manifold UpperHalfPlane ComplexConjugate

local notation "ComplexModel" => 𝓘(ℝ, ℂ)
local notation "PlaneModel" => 𝓘(ℝ, Plane)
local notation "direction" => T3NativeWPUnits.normalizedDirection
local notation "nativeField" => fun G x y => T3QuadraticDictionary.field G (direction G x y)
local notation "nativeMu" => fun G x y => T3QuadraticDictionary.mu G (direction G x y)

set_option autoImplicit false in
/-- The existing member smallness bound is the smallness input of the normalized MRMT. -/
theorem member_mrmt_small (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    letI := normedGroup hSB G
    LocalMaximalityWPNorm.evaluationConstant systole * ‖nativeField G x y‖ < 1 := by
  letI := normedGroup hSB G
  rw [T3NativeWPUnits.normalized_native_norm hSB G]
  exact hsmall

set_option autoImplicit false in
set_option maxHeartbeats 2000000 in
/-- The planar coefficient used by the native MRMT on the normalized member. -/
def memberCoefficient (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B) : ℂ → ℂ :=
  letI := normedGroup hSB G
  letI := normedSpace hSB G
  WPNativePlanarBeltramiRepresentatives.preferredPlane
    (WPNativeReflectedCoverCoefficient.nativeCoefficient MeasurableFrame.canonicalCover G.rho
      G.compatible G.positive G.measurable G.metric G.assembled G.group G.disjoint
      G.analytic G.projection G.quotient G.projection_eq G.localDiffeo G.pullback
      systole systole_pos (c1_systole_lower hSB G) G.signBase G.signPositive (nativeField G x y))

set_option autoImplicit false in
set_option maxHeartbeats 2000000 in
/-- The actual planar coefficient satisfies the base deck transformation formula on ℍ. -/
theorem member_coefficient_covariance (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (γ : G.group) (z : ℍ) :
    memberCoefficient G x y hSB ((γ : ℍ ≃ᵢ ℍ) z : ℂ) *
        conj (WPNativeQuadraticPullback.deckDerivative (γ : ℍ ≃ᵢ ℍ) z) /
        WPNativeQuadraticPullback.deckDerivative (γ : ℍ ≃ᵢ ℍ) z =
      memberCoefficient G x y hSB (z : ℂ) := by
  unfold memberCoefficient
  exact WPNativePlanarBeltramiRepresentatives.native_preferred_covariance
    MeasurableFrame.canonicalCover G.rho G.compatible G.positive G.measurable
    G.metric G.assembled G.group G.disjoint G.analytic G.projection G.quotient
    G.projection_eq G.localDiffeo G.pullback systole systole_pos (c1_systole_lower hSB G)
    G.signBase G.signPositive (nativeField G x y) γ z

local notation "upperDomain" f => (f '' Set.range (fun z : ℍ => (z : ℂ)))

set_option autoImplicit false in
/-- Restrict a planar homeomorphism to the upper half-plane and its image. -/
def upperImage (f : ℂ ≃ₜ ℂ) : ℍ ≃ₜ ↥(upperDomain f) where
  toFun z := ⟨f (z : ℂ), ⟨(z : ℂ), ⟨z, rfl⟩, rfl⟩⟩
  invFun z := ⟨f.symm z.val, by
    obtain ⟨v, ⟨w, rfl⟩, hv⟩ := z.property
    rw [← hv, f.symm_apply_apply]
    exact w.im_pos⟩
  left_inv z := UpperHalfPlane.coe_injective (f.symm_apply_apply (z : ℂ))
  right_inv z := Subtype.ext (f.apply_symm_apply z.val)
  continuous_toFun := (f.continuous.comp UpperHalfPlane.continuous_coe).subtype_mk _
  continuous_invFun := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
    (f.symm.continuous.comp continuous_subtypeVal)

set_option autoImplicit false in
/-- Express the restricted planar solution in the coordinates given by b. -/
def reparametrize (f : ℂ ≃ₜ ℂ) (b : ℍ ≃ₜ ↥(upperDomain f)) : ℍ ≃ₜ ℍ :=
  (upperImage f).trans b.symm

set_option autoImplicit false in
/-- Reparametrizing the base universal cover gives a covering of the same marked surface. -/
theorem transported_cover (G : Geometry) (U : ℍ ≃ₜ ℍ) :
    IsCoveringMap (G.projection ∘ U.symm) ∧ Function.Surjective (G.projection ∘ U.symm) := by
  have hcov := WPNativeComplexCover.actual_covering G.group G.projection G.quotient
    G.projection_eq G.disjoint
  have hsurj := WPNativeComplexCover.actual_surjective G.group G.projection G.quotient
    G.projection_eq
  exact ⟨hcov.comp_homeomorph U.symm, hsurj.comp U.symm.surjective⟩

set_option autoImplicit false in
/-- The fibers of the transported projection are the orbits of the conjugated base action. -/
theorem transported_fiber_iff (G : Geometry) (U : ℍ ≃ₜ ℍ) (z w : ℍ) :
    (G.projection ∘ U.symm) z = (G.projection ∘ U.symm) w ↔
      ∃ γ : G.group, U ((γ : ℍ ≃ᵢ ℍ) (U.symm z)) = w := by
  change G.projection (U.symm z) = G.projection (U.symm w) ↔ _
  rw [WPNativeComplexCover.actual_fiber_iff G.group G.projection G.quotient G.projection_eq]
  constructor
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, (congrArg U hγ).trans (U.apply_symm_apply w)⟩
  · rintro ⟨γ, hγ⟩
    exact ⟨γ, U.injective (hγ.trans (U.apply_symm_apply w).symm)⟩

set_option autoImplicit false in
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
/-- Supply the projection, covering and surjectivity to the native member constructor. -/
def ofTransportedCover (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hsmall : T3NativeAnalyticInputsBoundEq.bound x y < 1)
    (U : ℍ ≃ₜ ℍ) (phi : Space → ℝ)
    (smh : letI := LocalMaximalityCurveModelVolume.baseMetric
      letI := ThinPartRealModel.chartedSpace Space
      IsLocalDiffeomorph ComplexModel PlaneModel ω (G.projection ∘ U.symm))
    (hgh : ∀ (z : ℍ) (v u : TangentSpace ComplexModel z),
      (LocalMaximalityCurveMetric.bundle (g0 := G.metric) (nativeMu G x y)
        (T3QuadraticDictionary.mu_compatible G (direction G x y))
        MeasurableFrame.canonicalCover phi
        (T3NativeAnalyticEnergyProofAlias.inputs hSB G x y hsmall).2.2.1).g.inner
          ((G.projection ∘ U.symm) z)
          (mfderiv ComplexModel ComplexModel (G.projection ∘ U.symm) z v)
          (mfderiv ComplexModel ComplexModel (G.projection ∘ U.symm) z u) =
        upperMetric z (ThinPartFermiCovering.realTangent z v)
          (ThinPartFermiCovering.realTangent z u)) :
    NativeRegionTwoFamily.MemberCover G x y hSB hsmall :=
  NativeMemberCover.ofCovering G x y hSB hsmall phi (G.projection ∘ U.symm) smh hgh
    (transported_cover G U).1 (transported_cover G U).2

end Bolza.NativeMemberCoverBers

#print axioms Bolza.NativeMemberCoverBers.member_mrmt_small
#print axioms Bolza.NativeMemberCoverBers.memberCoefficient
#print axioms Bolza.NativeMemberCoverBers.member_coefficient_covariance
#print axioms Bolza.NativeMemberCoverBers.upperImage
#print axioms Bolza.NativeMemberCoverBers.reparametrize
#print axioms Bolza.NativeMemberCoverBers.transported_cover
#print axioms Bolza.NativeMemberCoverBers.transported_fiber_iff
#print axioms Bolza.NativeMemberCoverBers.ofTransportedCover
