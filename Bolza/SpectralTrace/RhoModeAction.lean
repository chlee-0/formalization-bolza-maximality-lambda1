/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.KernelActionDomain
import Bolza.SpectralTrace.SigmaModeDomainRows
import Bolza.SpectralTrace.SigmaModeRowsSpectral
import Bolza.SpectralTrace.TheoryFirst.SigmaTriangularMode

/-! Row action for a smooth mode over a bounded fundamental domain. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoModeAction

open MeasureTheory
open scoped UpperHalfPlane Matrix InnerProductSpace BigOperators
open EigenfunctionMultiplierDisk (upperCoordinates)
open SectorCountingBase (spectralParameter)
open TheoryFirst.SigmaTriangularMode (transform)
open SigmaModeDomainBase
open SigmaModeDomainRows
open SigmaModeRowsBase (testHeight testRadius)
open SigmaModeRowsSpectral (spectral_eq)
open AbelTriangularHalfTest (triangular)
open SphericalTransformData (phase)

/-- The line transform of the triangular test at the supplied height and radius. -/
def triangularTransform (c R : ℝ) (r : ℂ) : ℂ :=
  ∫ t : ℝ, (triangular c R t : ℂ) * phase r t

variable {Γ ι : Type*} [Group Γ] [MulAction Γ ℍ] [Fintype ι] [DecidableEq ι]
  [IsIsometricSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ] [SMulInvariantMeasure Γ ℍ volume]
  [Countable Γ] (χ : Γ →* Matrix.unitaryGroup ι ℂ) (F : Set ℍ) (hF : MeasurableSet F)
  (o : ℍ) (B : ℝ) (hbounded : ∀ w ∈ F, dist o w ≤ B)

theorem action_norm_at {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (hfund : IsFundamentalDomain Γ F volume)
    (e : ℝ) (v : DomainL2 F ι) (u : ℍ → ι → ℂ)
    (hχ : ∀ γ w, u (γ • w) = (χ γ).val *ᵥ u w)
    (hu : ∀ i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u a i) w = (e : ℂ) * u w i)
    (hvu : (v : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F] fun w => WithLp.toLp 2 (u w)) :
    ∀ z i, ‖inner ℂ v (kernelRowAt χ F hc hR hF o B hbounded z i)‖ =
      ‖triangularTransform c R (spectralParameter e) * u z i‖ := by
  intro z i
  have he' (j : ι) (w : ℍ) :
      TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u a j) w =
        (1 / 4 + spectralParameter e ^ 2) * u w j := by
    rw [spectral_eq, he]
  have hmode : (∫ w in F, halfKernelAt c R χ z w *ᵥ u w) = triangularTransform c R (spectralParameter e) • u z :=
    KernelActionDomain.kernel_action χ hc hR F hF hfund o B hbounded z
      (spectralParameter e) u hχ hu he'
  have hrepl : (∫ w in F, halfKernelAt c R χ z w *ᵥ WithLp.ofLp (v w)) =
      ∫ w in F, halfKernelAt c R χ z w *ᵥ u w := by
    apply integral_congr_ae
    filter_upwards [hvu] with w hw
    rw [hw, WithLp.ofLp_toLp]
  rw [inner_kernelRowAt, hrepl, hmode, RCLike.norm_conj] <;> rfl

theorem action_norm (hfund : IsFundamentalDomain Γ F volume)
    (e : ℝ) (v : DomainL2 F ι) (u : ℍ → ι → ℂ)
    (hχ : ∀ γ w, u (γ • w) = (χ γ).val *ᵥ u w)
    (hu : ∀ i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u a i) w = (e : ℂ) * u w i)
    (hvu : (v : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F] fun w => WithLp.toLp 2 (u w)) :
    ∀ z i, ‖inner ℂ v (kernelRow χ F hF o B hbounded z i)‖ =
      ‖transform (spectralParameter e) * u z i‖ :=
  action_norm_at χ F hF o B hbounded (c := testHeight) (R := testRadius)
    (by norm_num [testHeight]) (by norm_num [testRadius]) hfund e v u hχ hu he hvu

#print axioms action_norm_at

end Bolza.SpectralTrace.RhoModeAction
