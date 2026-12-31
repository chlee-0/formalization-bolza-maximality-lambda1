/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPairedFrames

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalPair

open Filter
open PaperSkeleton.Theta (Point)
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open AC0070ThetaDistortionFrames (mirror shearMap)
open AC0070ThetaDistortionPairedFrames (collar_pair_of_framed_equivariance)
open AC0070ThetaDistortionShear (shearCoefficient)
open scoped UpperHalfPlane Topology

/-- Use the actual positive length differential at the twist image to
absorb the intermediate frame. The pair has the physical squared shear
for either common orientation of the sewn bank frames. -/
theorem physical_pair_of_matched_differentials (p : Point) (i : Fin 3)
    (L T : ℍ ≃ₜ ℍ) (z z' : ℍ) (flip : Bool)
    {σ R : ℂ → ℂ} {C B : ℂ →L[ℝ] ℂ} {α α' β β' δ : ℂ}
    (hα : α ≠ 0) (hα' : α' ≠ 0) (hβ : β ≠ 0) (hβ' : β' ≠ 0) (hδ : δ ≠ 0)
    (hPoint : σ (T z : ℂ) = (T z' : ℂ))
    (hdL : DifferentiableAt ℝ (upperExpression L) (T z : ℂ))
    (hdL' : DifferentiableAt ℝ (upperExpression L) (T z' : ℂ))
    (hDet : 0 < realDet (fderiv ℝ (upperExpression L) (T z : ℂ)))
    (hdT : DifferentiableAt ℝ (upperExpression T) (z : ℂ))
    (hdT' : DifferentiableAt ℝ (upperExpression T) (z' : ℂ))
    (hdσ : HasFDerivAt σ C (T z : ℂ))
    (hdR : HasFDerivAt R B (upperExpression L (T z : ℂ)))
    (hEq : upperExpression L ∘ σ =ᶠ[𝓝 (T z : ℂ)] R ∘ upperExpression L)
    (hSource : ∀ v, C v = β' * mirror (β⁻¹ * v))
    (hTarget : ∀ v, B v = δ * mirror v)
    (hT : ∀ v, fderiv ℝ (upperExpression T) (z : ℂ) v =
      β * shearMap (if flip then -shearCoefficient p i else shearCoefficient p i) (α⁻¹ * v))
    (hT' : ∀ v, fderiv ℝ (upperExpression T) (z' : ℂ) v =
      β' * shearMap (if flip then -shearCoefficient p i else shearCoefficient p i) (α'⁻¹ * v)) :
    let d := CalibrationSum.distortion (coeff L) (T z)
    CalibrationSum.distortion (coeff (T.trans L)) z +
      CalibrationSum.distortion (coeff (T.trans L)) z' ≤
        2 * (d + shearCoefficient p i ^ 2 / 4 * (11 / 10 * (1 + d) + 11 * d)) := by
  dsimp only
  let A := fderiv ℝ (upperExpression L) (T z : ℂ)
  let D := A.comp (ContinuousLinearMap.mul ℝ ℂ β)
  have hD : 0 < realDet D := by
    have h := (LengthMap.conformal_change (D := A) (D' := D) hβ one_ne_zero
      (fun v => (one_mul (A (β * v))).symm)).1
    rw [h]
    exact mul_pos (mul_pos (Complex.normSq_pos.mpr one_ne_zero) (Complex.normSq_pos.mpr hβ)) hDet
  have hL (v : ℂ) : A v = 1 * D (β⁻¹ * v) := by
    change A v = 1 * A (β * (β⁻¹ * v))
    rw [one_mul, ← mul_assoc, mul_inv_cancel₀ hβ, one_mul]
  let b := if flip then -shearCoefficient p i else shearCoefficient p i
  have hPair := collar_pair_of_framed_equivariance L T z z' D b
    (inv_ne_zero hβ) (inv_ne_zero hβ') one_ne_zero (inv_ne_zero hα) (inv_ne_zero hα') hδ hD
    hPoint hdL hdL' hdT hdT' hdσ hdR hEq
    (fun v => by simpa only [inv_inv] using hSource v) hTarget hL
    (fun v => by simpa only [inv_inv] using hT v)
    (fun v => by simpa only [inv_inv] using hT' v)
  have hb : b ^ 2 = shearCoefficient p i ^ 2 := by
    cases flip <;> simp [b]
  simpa only [hb] using hPair

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionCanonicalPair
