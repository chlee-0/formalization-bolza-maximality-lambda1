/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.TheoryFirst.CompactConvolution
import Bolza.SpectralTrace.AbelHalfTestCentreL2
import Bolza.SpectralTrace.NativeDeckVolume
import Bolza.Q1BDeckActionInstances.Proper

/-!
# The triangular half-test in the native hyperbolic measure

The L² estimate for each center gives absolute integrability of
the product of two translates of the triangular Abel inverse.

The theorem `finite_cells` applies
`CompactConvolution.convolution_trace_eq_finset_cells` to this kernel.
The hypotheses include a bounded measurable fundamental domain for
the same hyperbolic volume used in the convolution.
-/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.TheoryFirst.AbelConvolution

open MeasureTheory Set
open scoped UpperHalfPlane BigOperators
open AbelDistanceSupport (distanceProfile distanceProfile_eq_zero)
open AbelTriangularHalfTest (triangular triangular_eq_zero)
open CompactConvolution
open TwistedKernel (summand)

/-- Absolute integrability of the two-centre product for the literal
triangular inverse. Both factors use the same native hyperbolic area. -/
theorem integrable_two_centre {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (z w : ℍ) :
    Integrable (fun u : ℍ =>
      distanceProfile (triangular c R) (dist z u) *
        distanceProfile (triangular c R) (dist u w)) volume := by
  apply integrable_mul_of_memLp_two (AbelHalfTestCentreL2.memLp_at hc hR z)
  simpa only [dist_comm] using AbelHalfTestCentreL2.memLp_at hc hR w

/-- Exact support radius of the native two-centre convolution. -/
theorem convolution_eq_zero {c R : ℝ} (hR : 0 ≤ R) {z w : ℍ}
    (hzw : 2 * R < dist z w) :
    convolution volume (distanceProfile (triangular c R)) z w = 0 := by
  apply convolution_eq_zero_of_two_mul_lt volume _ ?_ hzw
  intro t ht
  exact distanceProfile_eq_zero hR (fun _ hs => triangular_eq_zero hs)
    (ht.le.trans (le_abs_self t))

/-- The individual `eta` coefficient of geometric unfolding, with the
integrability premise now supplied from native centre L². -/
theorem finite_cells {Γ ι : Type*} [Group Γ] [Countable Γ]
    [Fintype ι] [DecidableEq ι] [MulAction Γ ℍ] [IsIsometricSMul Γ ℍ]
    [MeasurableConstSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ]
    [SMulInvariantMeasure Γ ℍ volume]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (F : Set ℍ) (hF : MeasurableSet F) (hfund : IsFundamentalDomain Γ F volume)
    (o : ℍ) (B : ℝ) (hbounded : ∀ w ∈ F, dist o w ≤ B) :
    ∃ s : Finset Γ, ∀ z ∈ F, ∀ w ∈ F, ∀ η : Γ,
      convolution volume (distanceProfile (triangular c R)) z (η • w) *
          Matrix.trace (χ η).val =
        ∑ γ ∈ s, ∫ u in F,
          Matrix.trace
            (summand χ (distanceProfile (triangular c R)) z u γ *
              summand χ (distanceProfile (triangular c R)) u w (γ⁻¹ * η)) := by
  obtain ⟨s, hs⟩ := AbelDistanceSupport.distanceProfile_finite_window (Γ := Γ)
    F o B hbounded hR.le (fun _ h => triangular_eq_zero (c := c) h)
  refine ⟨s, ?_⟩
  intro z hz w hw η
  exact convolution_trace_eq_finset_cells χ _ hF hfund s z w η
    (fun u hu γ h => hs z hz u hu γ h)
    (integrable_two_centre hc hR z (η • w))

/-- The finite sum for a Bolza geometry and a supplied representation.
The domain `F` is bounded and measurable and is a fundamental domain
for the deck group with respect to hyperbolic volume. -/
theorem bolza_finite_cells (G : WPNativeBolzaEvaluation.Geometry)
    [Countable G.group] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : G.group →* Matrix.unitaryGroup ι ℂ) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (F : Set ℍ) (hF : MeasurableSet F)
    (hfund : letI := ThinPartAmbientCharts.action G.group
      IsFundamentalDomain G.group F (volume : Measure ℍ))
    (o : ℍ) (B : ℝ) (hbounded : ∀ w ∈ F, dist o w ≤ B) :
    letI := ThinPartAmbientCharts.action G.group
    ∃ s : Finset G.group, ∀ z ∈ F, ∀ w ∈ F, ∀ η : G.group,
      convolution volume (distanceProfile (triangular c R)) z (η • w) *
          Matrix.trace (χ η).val =
        ∑ γ ∈ s, ∫ u in F,
          Matrix.trace
            (summand χ (distanceProfile (triangular c R)) z u γ *
              summand χ (distanceProfile (triangular c R)) u w (γ⁻¹ * η)) := by
  letI := ThinPartAmbientCharts.action G.group
  letI : IsIsometricSMul G.group ℍ := ⟨fun g => by
    change Isometry ((g : ℍ ≃ᵢ ℍ) : ℍ → ℍ)
    exact (g : ℍ ≃ᵢ ℍ).isometry⟩
  letI := Q1BDeckActionInstances.Proper.properlyDiscontinuousSMul G
  letI := NativeDeckVolume.invariant G.group G.disjoint G.analytic
  exact finite_cells χ hc hR F hF hfund o B hbounded

end Bolza.SpectralTrace.TheoryFirst.AbelConvolution
