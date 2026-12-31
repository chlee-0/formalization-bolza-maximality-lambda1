/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BolzaFN.C7Theta.Octagon
public import Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisGeometry
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisSymmetry

open scoped UpperHalfPlane MatrixGroups
open Reference (surface)
open R2TriangleMap.TauCetiBolzaWitness (bolzaWitness)
open R2EOctagonBelyiSide.Action (octagonGroup)
open R2AOctagonGenerators.MatrixBase (D R)
open R2AOctagonGenerators.MatrixRelations (coe_R_pow_four)
open ThinPartUniformizingAction (nativeSL2 nativeSL2_apply)
open SpectralTrace.BolzaTriangleGeometryNormalizer (orientedGroup)
open SpectralTrace.BolzaTriangleGeometryQuotient (deckProjection)
open SpectralTrace.BolzaTriangleGeometryDeckAction
  (curveDeckAction curveDeckAction_commutes_hyperelliptic)
open WPNativeBolzaEvaluation (systole)
open Octagon (project comparison project_move project_rotation_four)
open AxisGeometry (axisLine axis_isometry axis_eq_vertical axis_shift side_mem)

def axisPath (g : orientedGroup) (t : ℝ) : (surface bolzaWitness).carrier :=
  project ((g : ℍ ≃ᵢ ℍ) (axisLine t))

theorem axisPath_continuous (g : orientedGroup) : Continuous (axisPath g) :=
  (comparison.homeomorph.continuous.comp
    (ThinPartEmbeddedCollar.ambientProjection_continuous octagonGroup)).comp
      ((g : ℍ ≃ᵢ ℍ).continuous.comp axis_isometry.continuous)

theorem axisPath_period (g : orientedGroup) :
    Function.Periodic (axisPath g) systole := by
  intro t
  have h : project (axisLine (t + systole)) = project (axisLine t) := by
    rw [← axis_shift]
    exact congrArg comparison.homeomorph
      (ThinPartAmbientCharts.projection_invariant octagonGroup ⟨nativeSL2 D, side_mem⟩
        (axisLine t))
  exact (project_move g (axisLine (t + systole))).trans
    ((congrArg (curveDeckAction comparison (deckProjection g)) h).trans
      (project_move g (axisLine t)).symm)

private theorem rotation_four_axis (t : ℝ) :
    (R2EOctagonBelyiSide.Action.rotation ^ 4) (axisLine t) = axisLine (-t) := by
  have hz (s : ℝ) : (axisLine s : ℂ) = (Real.exp s : ℂ) * Complex.I := by
    rw [axis_eq_vertical] <;> rfl
  let e : ℂ := Real.exp t
  have he : e ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos t).ne'
  have hdiv : 1 / -(e * Complex.I) = e⁻¹ * Complex.I := by
    apply (div_eq_iff (neg_ne_zero.mpr (mul_ne_zero he Complex.I_ne_zero))).mpr
    rw [show e⁻¹ * Complex.I * -(e * Complex.I) =
      -((e⁻¹ * e) * Complex.I ^ 2) by ring,
      inv_mul_cancel₀ he, one_mul, Complex.I_sq, neg_neg]
  apply UpperHalfPlane.coe_injective
  have hR : (R : Matrix (Fin 2) (Fin 2) ℝ) ^ 4 = !![0, 1; -1, 0] := by
    rw [← Matrix.SpecialLinearGroup.coe_pow, coe_R_pow_four]
  change ((nativeSL2 R ^ 4) (axisLine t) : ℂ) = _
  rw [← map_pow, nativeSL2_apply, UpperHalfPlane.coe_specialLinearGroup_apply]
  simpa [Algebra.algebraMap_self_apply, hR, hz, Real.exp_neg, Complex.ofReal_inv, e]
    using hdiv

/-- The involution reverses every translated axis with the origin at its
marked center. -/
theorem axisPath_neg (g : orientedGroup) (t : ℝ) :
    axisPath g (-t) = GlobalReciprocal.hyperelliptic (axisPath g t) := by
  let F : GluedCurve.Space → GluedCurve.Space := curveDeckAction comparison (deckProjection g)
  have h : project (axisLine (-t)) = GlobalReciprocal.hyperelliptic (project (axisLine t)) :=
    (congrArg project (rotation_four_axis t)).symm.trans (project_rotation_four (axisLine t))
  have hcommutes : F (GlobalReciprocal.hyperelliptic (project (axisLine t))) =
      GlobalReciprocal.hyperelliptic (F (project (axisLine t))) :=
    curveDeckAction_commutes_hyperelliptic comparison (deckProjection g) (project (axisLine t))
  have hneg : axisPath g (-t) = F (project (axisLine (-t))) := project_move g (axisLine (-t))
  have hpos : axisPath g t = F (project (axisLine t)) := project_move g (axisLine t)
  exact hneg.trans ((congrArg F h).trans
    (hcommutes.trans (congrArg GlobalReciprocal.hyperelliptic hpos.symm)))

end Bolza.PaperSkeleton.BolzaFN.C7Theta.AxisSymmetry
