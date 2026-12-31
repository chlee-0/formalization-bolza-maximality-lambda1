/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPlacedReflection

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPairedFrames

open Complex Filter
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open AC0070ThetaDistortionFrames (mirror shearMap collar_pair_of_lift_derivatives)
open scoped UpperHalfPlane ComplexConjugate Topology

local notation "DMap" => ℂ →L[ℝ] ℂ

private theorem mirror_mirror (v : ℂ) : mirror (mirror v) = v := by
  change -conj (-conj v) = v
  simp

private theorem mirror_scale (c v : ℂ) : mirror (c * v) = conj c * mirror v := by
  change -conj (c * v) = conj c * (-conj v)
  rw [map_mul, mul_neg]

/-- Express the reflected derivative in the two source Fermi frames.
The target reflection is allowed any nonzero reversing conformal factor. -/
theorem reflected_length_in_frames {f σ R : ℂ → ℂ} {x : ℂ}
    {A A' C B D : DMap} {α β α' δ : ℂ}
    (hα : α ≠ 0) (hα' : α' ≠ 0)
    (hA : HasFDerivAt f A x) (hA' : HasFDerivAt f A' (σ x))
    (hσ : HasFDerivAt σ C x) (hR : HasFDerivAt R B (f x))
    (he : f ∘ σ =ᶠ[𝓝 x] R ∘ f)
    (hLength : ∀ v, A v = β * D (α * v))
    (hSource : ∀ v, C v = α'⁻¹ * mirror (α * v))
    (hTarget : ∀ v, B v = δ * mirror v) (v : ℂ) :
    A' v = (δ * conj β) * (mirror.comp (D.comp mirror)) (α' * v) := by
  have h := (hA'.comp x hσ).fderiv.symm.trans
    ((hR.comp x hA).congr_of_eventuallyEq he).fderiv
  let u := α⁻¹ * mirror (α' * v)
  have hu : α * u = mirror (α' * v) := by
    change α * (α⁻¹ * mirror (α' * v)) = mirror (α' * v)
    rw [← mul_assoc, mul_inv_cancel₀ hα, one_mul]
  have hv : C u = v := by
    rw [hSource, hu, mirror_mirror, ← mul_assoc, inv_mul_cancel₀ hα', one_mul]
  have hEval := congrArg (fun L : DMap => L u) h
  change A' (C u) = B (A u) at hEval
  rw [hv, hTarget, hLength, hu, mirror_scale, ← mul_assoc] at hEval
  exact hEval

/-- Pointwise density estimate for a single pair of native lifts,
assuming the local twist chart and its reflected chart are read in
their physical tangent frames. -/
theorem collar_pair_of_framed_equivariance (L T : ℍ ≃ₜ ℍ) (z z' : ℍ) (D : DMap) (a : ℝ)
    {σ R : ℂ → ℂ} {C B : DMap} {α α' β γ γ' δ : ℂ}
    (hα : α ≠ 0) (hα' : α' ≠ 0) (hβ : β ≠ 0) (hγ : γ ≠ 0) (hγ' : γ' ≠ 0)
    (hδ : δ ≠ 0) (hD : 0 < realDet D)
    (hPoint : σ (T z : ℂ) = (T z' : ℂ))
    (hdL : DifferentiableAt ℝ (upperExpression L) (T z : ℂ))
    (hdL' : DifferentiableAt ℝ (upperExpression L) (T z' : ℂ))
    (hdT : DifferentiableAt ℝ (upperExpression T) (z : ℂ))
    (hdT' : DifferentiableAt ℝ (upperExpression T) (z' : ℂ))
    (hdσ : HasFDerivAt σ C (T z : ℂ))
    (hdR : HasFDerivAt R B (upperExpression L (T z : ℂ)))
    (hEq : upperExpression L ∘ σ =ᶠ[𝓝 (T z : ℂ)] R ∘ upperExpression L)
    (hSource : ∀ v, C v = α'⁻¹ * mirror (α * v))
    (hTarget : ∀ v, B v = δ * mirror v)
    (hLength : ∀ v, fderiv ℝ (upperExpression L) (T z : ℂ) v = β * D (α * v))
    (hTwist : ∀ v, fderiv ℝ (upperExpression T) (z : ℂ) v = α⁻¹ * shearMap a (γ * v))
    (hTwist' : ∀ v, fderiv ℝ (upperExpression T) (z' : ℂ) v = α'⁻¹ * shearMap a (γ' * v)) :
    let d := CalibrationSum.distortion (coeff L) (T z)
    CalibrationSum.distortion (coeff (T.trans L)) z +
      CalibrationSum.distortion (coeff (T.trans L)) z' ≤
        2 * (d + a ^ 2 / 4 * (11 / 10 * (1 + d) + 11 * d)) := by
  have hd : HasFDerivAt (upperExpression L)
      (fderiv ℝ (upperExpression L) (T z' : ℂ)) (σ (T z : ℂ)) := by
    rw [hPoint]
    exact hdL'.hasFDerivAt
  have hLength' := reflected_length_in_frames hα hα' hdL.hasFDerivAt hd hdσ hdR hEq
    hLength hSource hTarget
  have hβ' : δ * conj β ≠ 0 := mul_ne_zero hδ ((map_ne_zero (starRingEnd ℂ)).mpr hβ)
  exact collar_pair_of_lift_derivatives L T z z' D a hα hβ hγ hα' hβ' hγ' hD
    hdL hdL' hdT hdT' hLength hLength' hTwist hTwist'

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPairedFrames
