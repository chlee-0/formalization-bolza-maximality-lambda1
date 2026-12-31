/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.KernelActionDomain
import Bolza.SpectralTrace.SigmaModeDomainRows
import Bolza.SpectralTrace.SigmaModeRowsSpectral
import Bolza.SpectralTrace.TheoryFirst.SigmaTriangularMode

/-! One-mode sigma exclusion over a bounded fundamental domain. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaModeDomain

open MeasureTheory
open scoped UpperHalfPlane Matrix InnerProductSpace BigOperators
open EigenfunctionMultiplierDisk (upperCoordinates)
open SectorCountingBase (spectralParameter)
open TheoryFirst.SigmaTriangularMode (transform four_lt_of_triangular_mode)
open SigmaModeDomainBase
open SigmaModeDomainRows
open SigmaModeRowsBase (testHeight testRadius)
open SigmaModeRowsL2 (norm_sq_eq_integral_of_ae)
open SigmaModeRowsSpectral (spectral_eq)

variable {Γ ι : Type*} [Group Γ] [MulAction Γ ℍ] [Fintype ι] [DecidableEq ι]
  [IsIsometricSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ] [SMulInvariantMeasure Γ ℍ volume]
  [Countable Γ] (χ : Γ →* Matrix.unitaryGroup ι ℂ) (F : Set ℍ) (hF : MeasurableSet F)
  (o : ℍ) (B : ℝ) (hbounded : ∀ w ∈ F, dist o w ≤ B)

private theorem action_norm (hfund : IsFundamentalDomain Γ F volume)
    (e : ℝ) (v : DomainL2 F ι) (u : ℍ → ι → ℂ)
    (hχ : ∀ γ w, u (γ • w) = (χ γ).val *ᵥ u w)
    (hu : ∀ i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u a i) w = (e : ℂ) * u w i)
    (hvu : (v : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F] fun w => WithLp.toLp 2 (u w)) :
    ∀ z i, ‖inner ℂ v (kernelRow χ F hF o B hbounded z i)‖ =
      ‖transform (spectralParameter e) * u z i‖ := by
  intro z i
  have he' (j : ι) (w : ℍ) :
      TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u a j) w =
        (1 / 4 + spectralParameter e ^ 2) * u w j := by
    rw [spectral_eq, he]
  have hmode : (∫ w in F, halfKernel χ z w *ᵥ u w) = transform (spectralParameter e) • u z :=
    KernelActionDomain.kernel_action χ (c := testHeight) (R := testRadius)
      (by norm_num [testHeight]) (by norm_num [testRadius]) F hF hfund o B hbounded z
      (spectralParameter e) u hχ hu he'
  have hrepl : (∫ w in F, halfKernel χ z w *ᵥ WithLp.ofLp (v w)) =
      ∫ w in F, halfKernel χ z w *ᵥ u w := by
    apply integral_congr_ae
    filter_upwards [hvu] with w hw
    rw [hw, WithLp.ofLp_toLp]
  rw [inner_kernelRow, hrepl, hmode, RCLike.norm_conj] <;> rfl

/-- A unit L² class with a smooth equivariant eigenfunction representative has
eigenvalue above four under the bounded domain's row-energy cap. -/
theorem four_lt_of_smooth_mode (hF : MeasurableSet F) (o : ℍ) (B : ℝ)
    (hbounded : ∀ w ∈ F, dist o w ≤ B) (hfund : IsFundamentalDomain Γ F volume)
    (e : ℝ) (v : DomainL2 F ι) (u : ℍ → ι → ℂ) (hv : ‖v‖ = 1)
    (hχ : ∀ γ w, u (γ • w) = (χ γ).val *ᵥ u w)
    (hu : ∀ i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u a i) w = (e : ℂ) * u w i)
    (hvu : (v : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F] fun w => WithLp.toLp 2 (u w))
    (hgeom : (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖halfKernel χ z w i j‖ ^ 2) ≤ 911 / 1152) :
    4 < e := by
  have hnorm := norm_sq_eq_integral_of_ae v _ hvu
  rw [hv, one_pow] at hnorm
  refine four_lt_of_triangular_mode (volume.restrict F) v (kernelRow χ F hF o B hbounded)
    (fun w => WithLp.toLp 2 (u w)) e hv (MemLp.ae_eq hvu (Lp.memLp v)) hnorm.symm
    (Filter.Eventually.of_forall (action_norm χ F hF o B hbounded hfund e v u hχ hu he hvu))
    (kernelRow_integrable χ F hF o B hbounded) ?_
  simp_rw [kernelRow_norm_sq]
  exact hgeom

end Bolza.SpectralTrace.SigmaModeDomain
