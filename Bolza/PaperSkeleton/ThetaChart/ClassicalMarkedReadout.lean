/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.PaperSkeleton.ThetaChart.NativeMarkedReadout
import Bolza.WPNativeBeltramiDifferential

/-! Read the marked quotient of a supplied classical Beltrami solution from
its equivariance. At the zero coefficient the identity marks Bolza. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.WPNativeBeltramiDifferentialDirectAudit

open WPNativeBeltramiDifferential (antiPart linearPart realDet)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in
theorem identity_realization :
    linearPart (ContinuousLinearMap.id ℝ ℂ) = 1 ∧
    antiPart (ContinuousLinearMap.id ℝ ℂ) = 0 ∧
    realDet (ContinuousLinearMap.id ℝ ℂ) = 1 := by
  simp [linearPart, antiPart, realDet]

end Bolza.WPNativeBeltramiDifferentialDirectAudit

namespace Bolza.PaperSkeleton.ThetaChart.ClassicalMarkedReadout

open Model Reference
open NativeMarkedReadout (CoverMarking)
open WPNativeBeltramiDifferential (antiPart linearPart realDet)
open WPNativeQuadraticPullback (upperExpression upper_source_mem)
open scoped UpperHalfPlane Topology

/-- A conjugation of the deck groups transports the reference projection
fibers to the fibers of the classical quotient. -/
theorem coverMarking_of_equivariance (B : BolzaWitness)
    (F : WPNativeBeltramiComplex.fields B.geometry.rho) (X : GenusTwo)
    (U : ℍ ≃ₜ ℍ) (deck : B.geometry.group ≃ X.val.group)
    (hdeck : ∀ (g : B.geometry.group) (z : ℍ),
      U ((g : ℍ ≃ᵢ ℍ) z) = (deck g : ℍ ≃ᵢ ℍ) (U z))
    (hAnalytic : ∀ z : ℍ, AnalyticAt ℝ (upperExpression U) (z : ℂ))
    (hBeltrami : ∀ z : ℍ,
      let L := fderiv ℝ (upperExpression U) (z : ℂ)
      antiPart L = WPNativeUpperPlanarLInfinity.zeroExtend
          (QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput F) (z : ℂ) *
        linearPart L ∧ 0 < realDet L) :
    CoverMarking B F X U := by
  refine ⟨hAnalytic, hBeltrami, fun z w => ?_⟩
  change X.val.projection (U z) = X.val.projection (U w) ↔
    (surface B).projection z = (surface B).projection w
  rw [Straightening.Simplicity.projection_eq_iff_deck,
    Straightening.Simplicity.projection_eq_iff_deck]
  constructor
  · rintro ⟨δ, hδ⟩
    let g := deck.symm δ
    refine ⟨g, U.injective ?_⟩
    rw [hdeck, show deck g = δ from deck.apply_symm_apply δ, hδ]
  · rintro ⟨g, hg⟩
    exact ⟨deck g, (hdeck g z).symm.trans (congrArg U hg)⟩

private theorem coverCoefficient_zero (B : BolzaWitness) (z : ℍ) :
    QCNativeCoefficient.coverCoefficient B.geometry B.systoleInput 0 z = 0 := by
  letI := WPNativeBolzaEvaluation.normedGroup B.systoleInput B.geometry
  letI := WPNativeBolzaEvaluation.normedSpace B.systoleInput B.geometry
  simp [QCNativeCoefficient.coverCoefficient]

/-- The base surface with the identity marking solves the zero Beltrami
equation on its own cover. -/
theorem coverMarking_zero (B : BolzaWitness) (genus : HasGenus (surface B) 2) :
    CoverMarking B 0 ⟨surface B, genus⟩ (Homeomorph.refl ℍ) := by
  refine ⟨?_, ?_, fun _ _ => Iff.rfl⟩
  · intro z
    have h : id =ᶠ[𝓝 (z : ℂ)] upperExpression (Homeomorph.refl ℍ) := by
      filter_upwards [UpperHalfPlane.ofComplex.open_source.mem_nhds (upper_source_mem z)] with w hw
      exact (UpperHalfPlane.ofComplex.left_inv hw).symm
    exact (analyticAt_id : AnalyticAt ℝ id (z : ℂ)).congr h
  · intro z
    have h : upperExpression (Homeomorph.refl ℍ) =ᶠ[𝓝 (z : ℂ)] id := by
      filter_upwards [UpperHalfPlane.ofComplex.open_source.mem_nhds (upper_source_mem z)] with w hw
      exact UpperHalfPlane.ofComplex.left_inv hw
    dsimp only
    rw [((hasFDerivAt_id (z : ℂ)).congr_of_eventuallyEq h).fderiv,
      WPNativeUpperPlanarLInfinity.zeroExtend_coe, coverCoefficient_zero]
    obtain ⟨_, ha, hd⟩ := WPNativeBeltramiDifferentialDirectAudit.identity_realization
    rw [ha, hd, zero_mul]
    exact ⟨rfl, zero_lt_one⟩

/-- A marked classical chart solution at the zero coefficient reads the
actual Bolza class. -/
theorem moduliPoint_eq_at_zero (B : BolzaWitness) (genus : HasGenus (surface B) 2)
    {Y : GenusTwo} {V : ℍ ≃ₜ ℍ} (h : CoverMarking B 0 Y V) :
    moduliPoint Y = moduliPoint ⟨surface B, genus⟩ :=
  NativeMarkedReadout.moduliPoint_eq B h (coverMarking_zero B genus)

end Bolza.PaperSkeleton.ThetaChart.ClassicalMarkedReadout

#print axioms Bolza.PaperSkeleton.ThetaChart.ClassicalMarkedReadout.coverMarking_of_equivariance
#print axioms Bolza.PaperSkeleton.ThetaChart.ClassicalMarkedReadout.coverMarking_zero
#print axioms Bolza.PaperSkeleton.ThetaChart.ClassicalMarkedReadout.moduliPoint_eq_at_zero

set_option maxHeartbeats 3200000

run_cmd do
  for n in [
      ``Bolza.WPNativeBeltramiDifferential.linearPart,
      ``Bolza.WPNativeBeltramiDifferential.antiPart,
      ``Bolza.WPNativeBeltramiDifferential.realDet,
      ``Bolza.WPNativeBeltramiDifferential.decomposition,
      ``Bolza.WPNativeBeltramiDifferential.real_matrix,
      ``Bolza.WPNativeBeltramiDifferential.determinant,
      ``Bolza.WPNativeBeltramiDifferential.beltrami_determinant,
      ``Bolza.WPNativeBeltramiDifferential.zero_branch,
      ``Bolza.WPNativeBeltramiDifferential.upper_bound,
      ``Bolza.WPNativeBeltramiDifferential.lower_bound,
      ``Bolza.WPNativeBeltramiDifferential.determinant_pos,
      ``Bolza.WPNativeBeltramiDifferential.beltrami_injective,
      ``Bolza.WPNativeBeltramiDifferential.beltrami_bijective,
      ``Bolza.WPNativeBeltramiDifferential.beltramiEquiv,
      ``Bolza.WPNativeBeltramiDifferential.equiv_apply,
      ``Bolza.WPNativeBeltramiDifferential.inverse_bound,
      ``Bolza.WPNativeBeltramiDifferential.derivative_decomposition,
      ``Bolza.WPNativeBeltramiDifferential.coefficients_unique,
      ``Bolza.WPNativeBeltramiDifferential.equiv_left_inverse,
      ``Bolza.WPNativeBeltramiDifferential.equiv_right_inverse,
      ``Bolza.WPNativeBeltramiDifferential.inverse_opNorm,
      ``Bolza.WPNativeBeltramiDifferential.zero_iff_linearPart_zero,
      ``Bolza.WPNativeBeltramiDifferential.derivative_determinant,
      ``Bolza.WPNativeBeltramiDifferential.zero_or_positive,
      ``Bolza.WPNativeBeltramiDifferential.antiLinearMap,
      ``Bolza.WPNativeBeltramiDifferential.antiLinearMap_apply,
      ``Bolza.WPNativeBeltramiDifferential.antiLinearMap_linearPart,
      ``Bolza.WPNativeBeltramiDifferential.antiLinearMap_antiPart,
      ``Bolza.WPNativeBeltramiDifferential.antiLinearMap_determinant,
      ``Bolza.WPNativeBeltramiDifferentialDirectAudit.identity_realization,
      ``Bolza.WPNativeReflectedBanach.inclusion,
      ``Bolza.WPNativeReflectedBanach.reflectedSpace,
      ``Bolza.WPNativeReflectedBanach.fieldBCF,
      ``Bolza.WPNativeReflectedBanach.recoverLinear,
      ``Bolza.WPNativeReflectedBanach.reflectedComplete,
      ``Bolza.WPNativeCoverLocalInverse.inverseHomeomorph,
      ``Bolza.WPNativeCoverLocalInverse.coordinateHomeomorph,
      ``Bolza.WPNativeCoverDifferential.coordinateDifferential,
      ``Bolza.WPNativeCoverOrientation.complexDerivative,
      ``Bolza.WPNativeQuadraticDescent.descent,
      ``Bolza.WPNativeHarmonicPullback.fieldTensor,
      ``Bolza.WPNativeLInfinityAnnihilator.regularField,
      ``Bolza.WPNativeHarmonicDescent.admit,
      ``Bolza.WPNativeAmbientL2.family,
      ``Bolza.WPNativeAmbientL2.fromFunction,
      ``Bolza.WPNativeBeltramiField.coefficients,
      ``Bolza.WPNativeAmbientCoverCoefficient.fieldPullback,
      ``Bolza.WPNativeAmbientCoverCoefficient.scalarPullback,
      ``Bolza.WPNativeCoverMeasureTransport.upperPatch,
      ``Bolza.WPNativeCoverMeasureTransport.sourcePatch,
      ``Bolza.WPNativeAmbientCoefficientAE.upperCell,
      ``Bolza.WPNativeAmbientCoefficientAE.cellPoint,
      ``Bolza.WPNativeAmbientCoefficientAE.cellDifferential,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpper,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpperLinear,
      ``Bolza.WPNativeAmbientCoefficientAE.toUpperCLM,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinity,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinityLinear,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinityCLM,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper,
      ``Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper,
      ``Bolza.WPNativeUpperPlanarLInfinity.euclideanUpper,
      ``Bolza.WPNativeUpperPlanarLInfinity.density,
      ``Bolza.WPNativeUpperPlanarLInfinity.zeroExtend,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlane,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlaneLinear,
      ``Bolza.WPNativeUpperPlanarLInfinity.toPlaneCLM,
      ``Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane,
      ``Bolza.WPNativeUpperPlanarLInfinity.nativePlane,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.measurableVersion,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.boundedVersion,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.planeRepresentative,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.preferredPlane,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.plane_bound,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.native_preferred_bound,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.reflected_preferred_bound,
      ``Bolza.WPNativePlanarBeltramiRepresentatives.reflected_preferred_ae,
      ``Bolza.WPNativeUpperPlanarLInfinity.nativePlane_reflected,
      ``Bolza.WPNativeHarmonicDescent.inclusion_admit,
      ``Bolza.WPNativeLInfinityRetraction.field_norm,
      ``Bolza.LocalMaximalityCurveDensityTransport.sourceVolume_eq_native,
      ``Bolza.BeltramiTensor.coordinates_local,
      ``Bolza.BeltramiTensor.local_square,
      ``Bolza.BeltramiTensor.local_norm,
      ``Complex.basisOneI,
      ``Complex.coe_basisOneI_repr,
      ``Complex.conjCLE,
      ``Complex.det_conjAe,
      ``LinearMap.det_toMatrix,
      ``LinearMap.injective_iff_surjective,
      ``LinearEquiv.ofBijective,
      ``ContinuousLinearMap.opNorm_le_bound,
      ``HasFDerivAt.fderiv] do
    let info ← Lean.getConstInfo n
    if info.type.hasSorry then Lean.throwError m!"{n}: recovery in TYPE"
    if let some value := info.value? then
      if value.hasSorry then Lean.throwError m!"{n}: recovery in VALUE"

#print axioms Bolza.WPNativeBeltramiDifferential.linearPart
#print axioms Bolza.WPNativeBeltramiDifferential.antiPart
#print axioms Bolza.WPNativeBeltramiDifferential.realDet
#print axioms Bolza.WPNativeBeltramiDifferential.decomposition
#print axioms Bolza.WPNativeBeltramiDifferential.real_matrix
#print axioms Bolza.WPNativeBeltramiDifferential.determinant
#print axioms Bolza.WPNativeBeltramiDifferential.beltrami_determinant
#print axioms Bolza.WPNativeBeltramiDifferential.zero_branch
#print axioms Bolza.WPNativeBeltramiDifferential.upper_bound
#print axioms Bolza.WPNativeBeltramiDifferential.lower_bound
#print axioms Bolza.WPNativeBeltramiDifferential.determinant_pos
#print axioms Bolza.WPNativeBeltramiDifferential.beltrami_injective
#print axioms Bolza.WPNativeBeltramiDifferential.beltrami_bijective
#print axioms Bolza.WPNativeBeltramiDifferential.beltramiEquiv
#print axioms Bolza.WPNativeBeltramiDifferential.equiv_apply
#print axioms Bolza.WPNativeBeltramiDifferential.inverse_bound
#print axioms Bolza.WPNativeBeltramiDifferential.derivative_decomposition
#print axioms Bolza.WPNativeBeltramiDifferential.coefficients_unique
#print axioms Bolza.WPNativeBeltramiDifferential.equiv_left_inverse
#print axioms Bolza.WPNativeBeltramiDifferential.equiv_right_inverse
#print axioms Bolza.WPNativeBeltramiDifferential.inverse_opNorm
#print axioms Bolza.WPNativeBeltramiDifferential.zero_iff_linearPart_zero
#print axioms Bolza.WPNativeBeltramiDifferential.derivative_determinant
#print axioms Bolza.WPNativeBeltramiDifferential.zero_or_positive
#print axioms Bolza.WPNativeBeltramiDifferential.antiLinearMap
#print axioms Bolza.WPNativeBeltramiDifferential.antiLinearMap_apply
#print axioms Bolza.WPNativeBeltramiDifferential.antiLinearMap_linearPart
#print axioms Bolza.WPNativeBeltramiDifferential.antiLinearMap_antiPart
#print axioms Bolza.WPNativeBeltramiDifferential.antiLinearMap_determinant
#print axioms Bolza.WPNativeBeltramiDifferentialDirectAudit.identity_realization
#print axioms Bolza.WPNativeReflectedBanach.inclusion
#print axioms Bolza.WPNativeReflectedBanach.reflectedSpace
#print axioms Bolza.WPNativeReflectedBanach.fieldBCF
#print axioms Bolza.WPNativeReflectedBanach.recoverLinear
#print axioms Bolza.WPNativeReflectedBanach.reflectedComplete
#print axioms Bolza.WPNativeCoverLocalInverse.inverseHomeomorph
#print axioms Bolza.WPNativeCoverLocalInverse.coordinateHomeomorph
#print axioms Bolza.WPNativeCoverDifferential.coordinateDifferential
#print axioms Bolza.WPNativeCoverOrientation.complexDerivative
#print axioms Bolza.WPNativeQuadraticDescent.descent
#print axioms Bolza.WPNativeHarmonicPullback.fieldTensor
#print axioms Bolza.WPNativeLInfinityAnnihilator.regularField
#print axioms Bolza.WPNativeHarmonicDescent.admit
#print axioms Bolza.WPNativeAmbientL2.family
#print axioms Bolza.WPNativeAmbientL2.fromFunction
#print axioms Bolza.WPNativeBeltramiField.coefficients
#print axioms Bolza.WPNativeAmbientCoverCoefficient.fieldPullback
#print axioms Bolza.WPNativeAmbientCoverCoefficient.scalarPullback
#print axioms Bolza.WPNativeCoverMeasureTransport.upperPatch
#print axioms Bolza.WPNativeCoverMeasureTransport.sourcePatch
#print axioms Bolza.WPNativeAmbientCoefficientAE.upperCell
#print axioms Bolza.WPNativeAmbientCoefficientAE.cellPoint
#print axioms Bolza.WPNativeAmbientCoefficientAE.cellDifferential
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpper
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpperLinear
#print axioms Bolza.WPNativeAmbientCoefficientAE.toUpperCLM
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinity
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinityLinear
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.bcfInfinityCLM
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.reflectedUpper
#print axioms Bolza.WPNativeHarmonicCoefficientQuotient.nativeUpper
#print axioms Bolza.WPNativeUpperPlanarLInfinity.euclideanUpper
#print axioms Bolza.WPNativeUpperPlanarLInfinity.density
#print axioms Bolza.WPNativeUpperPlanarLInfinity.zeroExtend
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlane
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlaneLinear
#print axioms Bolza.WPNativeUpperPlanarLInfinity.toPlaneCLM
#print axioms Bolza.WPNativeUpperPlanarLInfinity.reflectedPlane
#print axioms Bolza.WPNativeUpperPlanarLInfinity.nativePlane
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.measurableVersion
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.boundedVersion
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.planeRepresentative
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.preferredPlane
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.plane_bound
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.native_preferred_bound
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.reflected_preferred_bound
#print axioms Bolza.WPNativePlanarBeltramiRepresentatives.reflected_preferred_ae
#print axioms Bolza.WPNativeUpperPlanarLInfinity.nativePlane_reflected
#print axioms Bolza.WPNativeHarmonicDescent.inclusion_admit
#print axioms Bolza.WPNativeLInfinityRetraction.field_norm
#print axioms Bolza.LocalMaximalityCurveDensityTransport.sourceVolume_eq_native
#print axioms Bolza.BeltramiTensor.coordinates_local
#print axioms Bolza.BeltramiTensor.local_square
#print axioms Bolza.BeltramiTensor.local_norm
#print axioms Complex.basisOneI
#print axioms Complex.coe_basisOneI_repr
#print axioms Complex.conjCLE
#print axioms Complex.det_conjAe
#print axioms LinearMap.det_toMatrix
#print axioms LinearMap.injective_iff_surjective
#print axioms LinearEquiv.ofBijective
#print axioms ContinuousLinearMap.opNorm_le_bound
#print axioms HasFDerivAt.fderiv
