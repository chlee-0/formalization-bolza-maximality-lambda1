/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.RhoModeAction
import Bolza.SpectralTrace.RhoTriangularModes

/-! The sum of the two transform weights is bounded by the integrated row energy. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoModeRows

open MeasureTheory
open scoped UpperHalfPlane Matrix InnerProductSpace BigOperators
open EigenfunctionMultiplierDisk (upperCoordinates)
open SectorCountingBase (spectralParameter)
open TheoryFirst.SigmaTriangularMode (transform)
open SigmaModeDomainBase
open SigmaModeDomainRows
open SigmaModeRowsBase (testHeight testRadius)
open RhoModeAction (triangularTransform)
open SigmaModeRowsL2 (norm_sq_eq_integral_of_ae)

variable {Γ ι : Type*} [Group Γ] [MulAction Γ ℍ] [Fintype ι] [DecidableEq ι]
  [IsIsometricSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ] [SMulInvariantMeasure Γ ℍ volume]
  [Countable Γ] (χ : Γ →* Matrix.unitaryGroup ι ℂ) (F : Set ℍ)

/-- At the supplied triangular height and radius, a finite orthonormal
family of smooth modes contributes the sum of its transform weights. -/
theorem finite_transform_sum_le_at {J : Type*} [Fintype J]
    {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (hfund : IsFundamentalDomain Γ F volume)
    (e : J → ℝ) (v : J → DomainL2 F ι) (u : J → ℍ → ι → ℂ)
    (hv : Orthonormal ℂ v)
    (hχ : ∀ j γ w, u j (γ • w) = (χ γ).val *ᵥ u j w)
    (hu : ∀ j i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u j w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ j i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u j a i) w = (e j : ℂ) * u j w i)
    (hvu : ∀ j, (v j : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F]
      fun w => WithLp.toLp 2 (u j w)) :
    (∑ j, ‖triangularTransform c R (spectralParameter (e j))‖ ^ 2) ≤
      ∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖halfKernelAt c R χ z w i j‖ ^ 2 := by
  have hnorm (j : J) : (∫ w in F, ‖(WithLp.toLp 2 (u j w) : EuclideanSpace ℂ ι)‖ ^ 2) = 1 := by
    have h := norm_sq_eq_integral_of_ae (v j) _ (hvu j)
    rw [hv.1 j, one_pow] at h
    exact h.symm
  have h := AiFiniteTrace.pretrace (volume.restrict F) v
    (kernelRowAt χ F hc hR hF o B hbounded)
    (fun j w => WithLp.toLp 2 (u j w))
    (fun j => triangularTransform c R (spectralParameter (e j))) _ hv
    (fun j => MemLp.ae_eq (hvu j) (Lp.memLp (v j))) hnorm
    (Filter.Eventually.of_forall (fun z j i =>
      RhoModeAction.action_norm_at χ F hF o B hbounded hc hR hfund
        (e j) (v j) (u j) (hχ j) (hu j) (he j) (hvu j) z i))
    (kernelRowAt_integrable χ F hF o B hbounded hc hR) le_rfl
  simpa only [kernelRowAt_norm_sq] using h

/-- The finite mode bound for the original triangular test. -/
theorem finite_transform_sum_le {J : Type*} [Fintype J] (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (hfund : IsFundamentalDomain Γ F volume)
    (e : J → ℝ) (v : J → DomainL2 F ι) (u : J → ℍ → ι → ℂ)
    (hv : Orthonormal ℂ v)
    (hχ : ∀ j γ w, u j (γ • w) = (χ γ).val *ᵥ u j w)
    (hu : ∀ j i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u j w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ j i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u j a i) w = (e j : ℂ) * u j w i)
    (hvu : ∀ j, (v j : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F]
      fun w => WithLp.toLp 2 (u j w)) :
    (∑ j, ‖transform (spectralParameter (e j))‖ ^ 2) ≤
      ∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖halfKernel χ z w i j‖ ^ 2 :=
  finite_transform_sum_le_at χ F (c := testHeight) (R := testRadius)
    (by norm_num [testHeight]) (by norm_num [testRadius]) hF o B hbounded hfund e v u hv hχ hu he hvu

#print axioms finite_transform_sum_le_at
#print axioms finite_transform_sum_le

/-- For any unitary twist, two orthonormal smooth modes contribute their two transform weights. -/
theorem transform_sum_le (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (hfund : IsFundamentalDomain Γ F volume)
    (e : Fin 2 → ℝ) (v : Fin 2 → DomainL2 F ι) (u : Fin 2 → ℍ → ι → ℂ)
    (hv : Orthonormal ℂ v)
    (hχ : ∀ j γ w, u j (γ • w) = (χ γ).val *ᵥ u j w)
    (hu : ∀ j i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u j w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ j i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u j a i) w = (e j : ℂ) * u j w i)
    (hvu : ∀ j, (v j : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F]
      fun w => WithLp.toLp 2 (u j w)) :
    ‖transform (spectralParameter (e 0))‖ ^ 2 + ‖transform (spectralParameter (e 1))‖ ^ 2 ≤
      ∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖halfKernel χ z w i j‖ ^ 2 := by
  simpa only [Fin.sum_univ_two] using
    finite_transform_sum_le χ F hF o B hbounded hfund e v u hv hχ hu he hvu

end Bolza.SpectralTrace.RhoModeRows
