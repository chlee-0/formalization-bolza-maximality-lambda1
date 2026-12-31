/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.TwistDensity
import Bolza.PaperSkeleton.IntegratedChart.ReferenceTwistCalibration
import Bolza.PaperSkeleton.IntegratedChart.CalibrationSum
import Bolza.PaperSkeleton.ThetaChart.ProjectiveDeckCovariance
import Mathlib.Tactic.NormNum

/-! The shear of the KY theta WP proposition in the exact FN arclength
normalization, and the local differential calculation for the two lifts. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionShear

open PaperSkeleton.Theta (Point)
open PaperSkeleton.WPLeaf (bolzaLength bolzaRatio)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open WPNativeBeltramiDifferential (antiPart linearPart realDet determinant)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open ThinPartEdgePrimitive (phase)
open scoped UpperHalfPlane Topology

/-- The constant off-diagonal entry of the twist differential
in the orthonormal Fermi frame. -/
def shearCoefficient (p : Point) (i : Fin 3) : ℝ :=
  bolzaLength * (p.ratios i - bolzaRatio) / (2 * phase (9 / 16))

theorem shear_bound (p : Point) (i : Fin 3) :
    |shearCoefficient p i| / 2 ≤ 1.43 * |p.ratios i - bolzaRatio| :=
  ReferenceTwistCalibration.normalized_shear_bound BolzaFN.length_pos.le le_rfl _

/-- The positive edge of the full collar receives the difference of the
two physical twists on the intermediate surface. -/
theorem shear_boundary_shift (p : Point) (i : Fin 3) :
    TwistCylinder.shift (9 / 16) (shearCoefficient p i) (9 / 16) =
      bolzaLength * p.ratios i - bolzaLength * bolzaRatio := by
  have hPhase : 0 < phase (9 / 16) :=
    (by norm_num : (0 : ℝ) < 0.5348).trans ReferenceTwistCalibration.phase_lower
  rw [shearCoefficient, TwistCylinder.shift_right_normalized _ _ _ hPhase.ne', mul_sub]

/-- The real matrix density agrees with the coefficient of the lift at a
point of positive determinant. -/
theorem matrixDistortion_eq_lift (U : ℍ ≃ₜ ℍ) (z : ℍ)
    (hdet : 0 < realDet (fderiv ℝ (upperExpression U) (z : ℂ))) :
    let D := fderiv ℝ (upperExpression U) (z : ℂ)
    TwistEnergy.matrixDistortion (D 1).re (D Complex.I).re (D 1).im (D Complex.I).im =
      CalibrationSum.distortion (coeff U) z := by
  dsimp only
  let D := fderiv ℝ (upperExpression U) (z : ℂ)
  have hLin : linearPart D ≠ 0 := by
    intro h
    have hneg : realDet D ≤ 0 := by
      rw [determinant, h, Complex.normSq_zero, zero_sub]
      exact neg_nonpos.mpr (Complex.normSq_nonneg _)
    exact (not_lt_of_ge hneg) hdet
  have hcoeff : coeff U (z : ℂ) = antiPart D / linearPart D := ite_eq_left z.im_pos
  have hμ : antiPart D = coeff U (z : ℂ) * linearPart D := by
    rw [hcoeff, div_mul_cancel₀ _ hLin]
  exact TwistDensity.matrixDistortion_eq_of_coeff D hμ hdet

/-- On the upper half-plane the expression of the composite is the
composition of the two upper-plane expressions. -/
theorem upperExpression_trans_eq (L T : ℍ ≃ₜ ℍ) {z : ℂ} (hz : 0 < z.im) :
    upperExpression (T.trans L) z = (upperExpression L ∘ upperExpression T) z := by
  let q : ℍ := ⟨z, hz⟩
  change upperExpression (T.trans L) (q : ℂ) =
    upperExpression L (upperExpression T (q : ℂ))
  rw [upperExpression_apply, upperExpression_apply, upperExpression_apply] <;> rfl

/-- The upper-plane expression of the composition has the derivative of
the length lift after the derivative of the twist lift. -/
theorem composition_hasFDerivAt (L T : ℍ ≃ₜ ℍ) (z : ℍ)
    (hL : DifferentiableAt ℝ (upperExpression L) (T z : ℂ))
    (hT : DifferentiableAt ℝ (upperExpression T) (z : ℂ)) :
    HasFDerivAt (upperExpression (T.trans L))
      ((fderiv ℝ (upperExpression L) (T z : ℂ)).comp
        (fderiv ℝ (upperExpression T) (z : ℂ))) (z : ℂ) := by
  have hAt : upperExpression T (z : ℂ) = (T z : ℂ) := upperExpression_apply _ _
  have hLength : HasFDerivAt (upperExpression L)
      (fderiv ℝ (upperExpression L) (T z : ℂ)) (upperExpression T (z : ℂ)) := by
    rw [hAt]
    exact hL.hasFDerivAt
  have hEq : upperExpression (T.trans L) =ᶠ[𝓝 (z : ℂ)]
      upperExpression L ∘ upperExpression T := by
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos] with w hw
    exact upperExpression_trans_eq L T hw
  exact (hLength.comp (z : ℂ) hT.hasFDerivAt).congr_of_eventuallyEq hEq

/-- Compose the local Lipschitz estimates on the same two native lifts. -/
theorem locally_lipschitz_composition (L T : ℍ ≃ₜ ℍ)
    (hL : ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression L) s)
    (hT : ∀ z : ℍ, ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression T) s)
    (z : ℍ) :
    ∃ C, ∃ s ∈ 𝓝 (z : ℂ), LipschitzOnWith C (upperExpression (T.trans L)) s := by
  obtain ⟨C, s, hs, hCL⟩ := hL (T z)
  obtain ⟨D, t, ht, hDT⟩ := hT z
  have hCont := hDT.continuousOn.continuousAt ht
  rw [← upperExpression_apply T z] at hs
  let V := (t ∩ upperExpression T ⁻¹' s) ∩ {v : ℂ | 0 < v.im}
  have hV : V ∈ 𝓝 (z : ℂ) := Filter.inter_mem
    (Filter.inter_mem ht (hCont.preimage_mem_nhds hs))
    (UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds z.im_pos)
  have hComp : LipschitzOnWith (C * D) (upperExpression L ∘ upperExpression T) V :=
    hCL.comp (hDT.mono fun _ hv => hv.1.1) fun _ hv => hv.1.2
  refine ⟨C * D, V, hV, ?_⟩
  intro x hx y hy
  rw [upperExpression_trans_eq L T hx.2, upperExpression_trans_eq L T hy.2]
  exact hComp hx hy

#print axioms composition_hasFDerivAt
#print axioms locally_lipschitz_composition

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionShear
