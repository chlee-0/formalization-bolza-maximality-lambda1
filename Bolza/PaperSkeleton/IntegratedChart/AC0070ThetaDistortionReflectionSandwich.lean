/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionDeckReflection

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReflectionSandwich

open Complex Filter
open PaperSkeleton.Model (Surface)
open ThinPartUniformizingAction (nativeSL2)
open WPNativeQuadraticPullback (upperExpression upperExpression_apply)
open AC0070ThetaDistortionDeckReflection (upper_composition_germ)
open AC0070ThetaDistortionFrames (mirror)
open AC0070ThetaDistortionLengthWitness (sheetReflection)
open AC0070ThetaDistortionPlacedReflection (sheetReflection_hasFDerivAt)
open scoped UpperHalfPlane MatrixGroups Topology ComplexConjugate

private theorem mirror_mul (a v : ℂ) : mirror (a * v) = conj a * mirror v := by
  change -conj (a * v) = conj a * (-conj v)
  rw [map_mul, mul_neg]

/-- The paired Möbius changes on the two sides of a reflection preserve
its reversing conformal derivative and change only its complex factor. -/
theorem moved_reflection_hasFDerivAt (a b : SL(2, ℝ)) (R : ℍ ≃ᵢ ℍ) (z : ℍ)
    (B : ℂ →L[ℝ] ℂ) {δ : ℂ} (hδ : δ ≠ 0)
    (hR : HasFDerivAt (upperExpression R) B (nativeSL2 a z : ℂ))
    (hB : ∀ v, B v = δ * mirror v) :
    ∃ (C : ℂ →L[ℝ] ℂ) (γ : ℂ), γ ≠ 0 ∧
      HasFDerivAt (upperExpression (nativeSL2 b ∘ R ∘ nativeSL2 a)) C (z : ℂ) ∧
      ∀ v, C v = γ * mirror v := by
  let f := upperExpression (nativeSL2 a)
  let g := upperExpression (nativeSL2 b)
  let r := upperExpression R
  obtain ⟨α, hα, hA⟩ := LengthMap.motion_deriv a z
  obtain ⟨β, hβ, hC⟩ := LengthMap.motion_deriv b (R (nativeSL2 a z))
  have hr : HasFDerivAt r B (f (z : ℂ)) := by
    change HasFDerivAt r B (upperExpression (nativeSL2 a) (z : ℂ))
    rwa [upperExpression_apply]
  have hC' : HasDerivAt g β ((r ∘ f) (z : ℂ)) := by
    change HasDerivAt g β (upperExpression R (upperExpression (nativeSL2 a) (z : ℂ)))
    rwa [upperExpression_apply, upperExpression_apply]
  have h := (hC'.hasFDerivAt.restrictScalars ℝ).comp (z : ℂ)
    (hr.comp (z : ℂ) (hA.hasFDerivAt.restrictScalars ℝ))
  have hEq := upper_composition_germ (nativeSL2 b) R (nativeSL2 a) z
  have hα' : conj α ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hα
  refine ⟨_, β * δ * conj α, mul_ne_zero (mul_ne_zero hβ hδ) hα',
    h.congr_of_eventuallyEq hEq, fun v => ?_⟩
  change B (v * α) * β = β * δ * conj α * mirror v
  rw [hB, mul_comm v α, mirror_mul]
  ring

/-- Recentering a whole-pant reflection at arbitrary native lifts
retains the reversing differential required by the distortion pair. -/
theorem deck_reflection_hasFDerivAt (X : Surface) (d₀ d₁ : X.group)
    (a : Bool × Bool → SL(2, ℝ)) (j : Bool × Bool) (z : ℍ) :
    let R := ((d₀ : ℍ ≃ᵢ ℍ).trans (sheetReflection a j)).trans (d₁ : ℍ ≃ᵢ ℍ)
    ∃ (C : ℂ →L[ℝ] ℂ) (γ : ℂ), γ ≠ 0 ∧
      HasFDerivAt (upperExpression R) C (z : ℂ) ∧ ∀ v, C v = γ * mirror v := by
  dsimp only
  obtain ⟨a₀, ha₀⟩ := X.orientation d₀
  obtain ⟨a₁, ha₁⟩ := X.orientation d₁
  rw [← ha₀, ← ha₁]
  obtain ⟨B, δ, hδ, hR, hB⟩ := sheetReflection_hasFDerivAt a j (nativeSL2 a₀ z)
  exact moved_reflection_hasFDerivAt a₀ a₁ (sheetReflection a j) z B hδ hR hB

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionReflectionSandwich
