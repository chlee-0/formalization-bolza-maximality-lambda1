/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionProjectionNull
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionShear

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPairedGoodSet

open Set Filter MeasureTheory
open PaperSkeleton.Model (Surface)
open WPNativeBeltramiDifferential (realDet)
open WPNativeQuadraticPullback (upperExpression)
open ThetaChart.ProjectiveDeckCovariance (coeff)
open AC0070ThetaDistortionProjectionNull (ae_all_lifts)
open scoped UpperHalfPlane

/-- A restricted measure-preserving seam reflection retains the same
almost-everywhere conditions at the point and its reflected partner. -/
theorem ae_good_pair {M : Type*} [MeasurableSpace M] {ν : Measure M}
    {C : Set M} {σ : M → M} (hσ : MeasurePreserving σ (ν.restrict C) (ν.restrict C))
    {G : M → Prop} (hG : ∀ᵐ x ∂ν, G x) :
    ∀ᵐ x ∂ν.restrict C, G x ∧ G (σ x) := by
  have h : ∀ᵐ x ∂ν.restrict C, G x := ae_restrict_of_ae hG
  filter_upwards [h, hσ.quasiMeasurePreserving.ae h] with x hx hx'
  exact ⟨hx, hx'⟩

/-- Pull the source exceptions through the inverse of the same twist lift.
The native twist measure, rather than upper-plane Euclidean measure, is
the change of variables. -/
theorem ae_source_conditions_after_twist (X Y : Surface)
    (S : X.carrier ≃ₜ Y.carrier) (T : ℍ ≃ₜ ℍ)
    (hS : MeasurePreserving S (PaperSkeleton.Model.volume X) (PaperSkeleton.Model.volume Y))
    (hT : ∀ z, Y.projection (T z) = S (X.projection z))
    {G : ℍ → Prop} (hG : ∀ᵐ z ∂(volume : Measure ℍ), G z) :
    ∀ᵐ y ∂PaperSkeleton.Model.volume Y, ∀ z, Y.projection z = y → G (T.symm z) := by
  have h := (hS.symm S.toMeasurableEquiv).quasiMeasurePreserving.ae (ae_all_lifts X hG)
  filter_upwards [h] with y hy
  intro z hz
  apply hy (T.symm z)
  change X.projection (T.symm z) = S.symm y
  apply S.injective
  rw [← hT, T.apply_symm_apply, S.apply_symm_apply]
  exact hz

/-- Install the source, intermediate and length-target conditions at all
lifts of the two paired native points. The target condition is stated on
the intermediate lift after applying the actual length map. -/
theorem ae_paired_lift_conditions (X Y : Surface)
    (S : X.carrier ≃ₜ Y.carrier) (T L : ℍ ≃ₜ ℍ)
    (hS : MeasurePreserving S (PaperSkeleton.Model.volume X) (PaperSkeleton.Model.volume Y))
    (hT : ∀ z, Y.projection (T z) = S (X.projection z))
    {C : Set Y.carrier} {σ : Y.carrier → Y.carrier}
    (hσ : MeasurePreserving σ ((PaperSkeleton.Model.volume Y).restrict C)
      ((PaperSkeleton.Model.volume Y).restrict C))
    {G₀ G₁ G₂ : ℍ → Prop}
    (h₀ : ∀ᵐ z ∂(volume : Measure ℍ), G₀ z)
    (h₁ : ∀ᵐ z ∂(volume : Measure ℍ), G₁ z)
    (h₂ : ∀ᵐ z ∂(volume : Measure ℍ), G₂ (L z)) :
    ∀ᵐ x ∂(PaperSkeleton.Model.volume Y).restrict C,
      ∀ z z', Y.projection z = x → Y.projection z' = σ x →
        (G₀ (T.symm z) ∧ G₁ z ∧ G₂ (L z)) ∧
        (G₀ (T.symm z') ∧ G₁ z' ∧ G₂ (L z')) := by
  have h : ∀ᵐ x ∂PaperSkeleton.Model.volume Y, ∀ z, Y.projection z = x →
      G₀ (T.symm z) ∧ G₁ z ∧ G₂ (L z) := by
    filter_upwards [ae_source_conditions_after_twist X Y S T hS hT h₀,
      ae_all_lifts Y h₁, ae_all_lifts Y h₂] with x hX hY hZ
    exact fun z hz => ⟨hX z hz, hY z hz, hZ z hz⟩
  filter_upwards [ae_good_pair hσ h] with x hx
  exact fun z z' hz hz' => ⟨hx.1 z hz, hx.2 z' hz'⟩

/-- Specialize the paired good set to positive length differentials and
the twist differentiability used by the same-lift chain rule. -/
theorem ae_paired_differentiability (X Y : Surface)
    (S : X.carrier ≃ₜ Y.carrier) (T L : ℍ ≃ₜ ℍ)
    (hS : MeasurePreserving S (PaperSkeleton.Model.volume X) (PaperSkeleton.Model.volume Y))
    (hT : ∀ z, Y.projection (T z) = S (X.projection z))
    {C : Set Y.carrier} {σ : Y.carrier → Y.carrier}
    (hσ : MeasurePreserving σ ((PaperSkeleton.Model.volume Y).restrict C)
      ((PaperSkeleton.Model.volume Y).restrict C))
    (hTwist : ∀ᵐ v : ℍ ∂(volume : Measure ℍ), DifferentiableAt ℝ (upperExpression T) (v : ℂ))
    (hLength : ∀ᵐ v : ℍ ∂(volume : Measure ℍ), DifferentiableAt ℝ (upperExpression L) (v : ℂ) ∧
      0 < realDet (fderiv ℝ (upperExpression L) (v : ℂ))) :
    ∀ᵐ x ∂(PaperSkeleton.Model.volume Y).restrict C,
      ∀ z z', Y.projection z = x → Y.projection z' = σ x →
        (DifferentiableAt ℝ (upperExpression T) (T.symm z : ℂ) ∧
          DifferentiableAt ℝ (upperExpression L) (z : ℂ) ∧
          0 < realDet (fderiv ℝ (upperExpression L) (z : ℂ))) ∧
        (DifferentiableAt ℝ (upperExpression T) (T.symm z' : ℂ) ∧
          DifferentiableAt ℝ (upperExpression L) (z' : ℂ) ∧
          0 < realDet (fderiv ℝ (upperExpression L) (z' : ℂ))) := by
  have h := ae_paired_lift_conditions X Y S T L hS hT hσ hTwist hLength
    (G₂ := fun _ => True) (ae_of_all _ fun _ => trivial)
  filter_upwards [h] with x hx
  intro z z' hz hz'
  obtain ⟨⟨hT₁, hL₁, _⟩, ⟨hT₂, hL₂, _⟩⟩ := hx z z' hz hz'
  exact ⟨⟨hT₁, hL₁⟩, ⟨hT₂, hL₂⟩⟩

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionPairedGoodSet
