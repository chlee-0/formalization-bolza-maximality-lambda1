/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EigenfunctionMultiplier
import Bolza.SpectralTrace.KernelActionDomainCell
import Bolza.SpectralTrace.KernelActionUnfoldMatrix
import Bolza.SpectralTrace.KernelActionUnfoldProfile
import Mathlib.MeasureTheory.SpecificCodomains.Pi

/-! The triangular kernel acts on smooth equivariant modes over a bounded fundamental domain. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.KernelActionDomain

open MeasureTheory Metric
open scoped UpperHalfPlane Matrix
open AbelDistanceSupport (distanceProfile distanceProfile_compact)
open AbelTriangularHalfTest (triangular triangular_eq_zero)
open SphericalTransformData (phase)
open EigenfunctionMultiplierDisk (upperCoordinates)
open KernelActionDomainCell (cell_unfold integrableOn_periodization)
open KernelActionUnfoldMatrix (kernel_mulVec_apply)
open KernelActionUnfoldProfile (integrable_profile_mul support_profile_mul)
open TwistedKernel (kernel)

variable {Γ ι : Type*} [Group Γ] [MulAction Γ ℍ] [IsIsometricSMul Γ ℍ]
  [ProperlyDiscontinuousSMul Γ ℍ] [SMulInvariantMeasure Γ ℍ volume]
  [Fintype ι] [DecidableEq ι]

private theorem kernel_eq_periodization (χ : Γ →* Matrix.unitaryGroup ι ℂ)
    {c R : ℝ} (hR : 0 ≤ R) (u : ℍ → ι → ℂ) (z w : ℍ) (i : ι)
    (hχ : ∀ γ w, u (γ • w) = (χ γ).val *ᵥ u w) :
    (kernel χ (distanceProfile (triangular c R)) z w *ᵥ u w) i =
      ∑ᶠ γ : Γ, distanceProfile (triangular c R) (dist z (γ • w)) * u (γ • w) i :=
  kernel_mulVec_apply χ _ (distanceProfile_compact hR (fun _ hs => triangular_eq_zero hs))
    u hχ z w i

/-- Each kernel-action component is integrable on the bounded cell. -/
theorem integrableOn_kernel_component (χ : Γ →* Matrix.unitaryGroup ι ℂ)
    {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (F : Set ℍ) (hF : MeasurableSet F)
    (o : ℍ) (B : ℝ) (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (u : ℍ → ι → ℂ) (i : ι)
    (hχ : ∀ γ w, u (γ • w) = (χ γ).val *ᵥ u w)
    (hu : ContDiffOn ℝ 2 (upperCoordinates (fun w => u w i)) UpperHalfPlane.upperHalfPlaneSet) :
    IntegrableOn (fun w => (kernel χ (distanceProfile (triangular c R)) z w *ᵥ u w) i) F := by
  let h : ℍ → ℂ := fun w => distanceProfile (triangular c R) (dist z w) * u w i
  have hi : Integrable h volume := integrable_profile_mul hc hR z hu
  have hs : Function.support h ⊆ closedBall z R := support_profile_mul hR.le z (fun w => u w i)
  exact (integrableOn_periodization (Γ := Γ) F hF o B hbounded z R hi hs).congr_fun_ae
    (Filter.Eventually.of_forall fun w =>
      (kernel_eq_periodization χ (c := c) hR.le u z w i hχ).symm)

/-- Unfold each component and apply the triangular multiplier on the plane. -/
theorem kernel_action [Countable Γ] (χ : Γ →* Matrix.unitaryGroup ι ℂ)
    {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (F : Set ℍ) (hF : MeasurableSet F)
    (hfund : IsFundamentalDomain Γ F volume) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (z : ℍ) (r : ℂ) (u : ℍ → ι → ℂ)
    (hχ : ∀ γ w, u (γ • w) = (χ γ).val *ᵥ u w)
    (hu : ∀ i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun v => u v i) w =
      (1 / 4 + r ^ 2) * u w i) :
    (∫ w in F, kernel χ (distanceProfile (triangular c R)) z w *ᵥ u w) =
      (∫ t : ℝ, (triangular c R t : ℂ) * phase r t) • u z := by
  funext i
  rw [eval_integral (f := fun w => kernel χ (distanceProfile (triangular c R)) z w *ᵥ u w)
    (fun j => integrableOn_kernel_component χ hc hR F hF o B hbounded z u j hχ (hu j)) i]
  let h : ℍ → ℂ := fun w => distanceProfile (triangular c R) (dist z w) * u w i
  have hi : Integrable h volume := integrable_profile_mul hc hR z (hu i)
  have hs : Function.support h ⊆ closedBall z R := support_profile_mul hR.le z (fun w => u w i)
  calc
    _ = ∫ w in F, ∑ᶠ γ : Γ, h (γ • w) :=
      integral_congr_ae (Filter.Eventually.of_forall fun w =>
        kernel_eq_periodization χ (c := c) hR.le u z w i hχ)
    _ = ∫ w, h w := cell_unfold F hF hfund o B hbounded z R hi hs
    _ = _ := EigenfunctionMultiplier.eigenfunction_multiplier hc hR r z (fun w => u w i)
      (hu i) (fun w _ => he i w)

end Bolza.SpectralTrace.KernelActionDomain
