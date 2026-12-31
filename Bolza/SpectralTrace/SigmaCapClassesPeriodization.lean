/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.SigmaCapClassesProfile
import Bolza.SpectralTrace.TheoryFirst.AbelConvolution
import Bolza.SpectralTrace.OrientedTriangleDomainAction
import Bolza.SpectralTrace.OrientedTriangleDomainPolygon

/-! Reindex the product of two finite periodizations over the doubled chamber. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SigmaCapClassesPeriodization

open MeasureTheory
open scoped UpperHalfPlane BigOperators
open BolzaTriangleGeometry (orientedFundamentalPolygon)
open BolzaTriangleGeometryNormalizer (orientedGroup)
open OrientedTriangleDomainAction OrientedTriangleDomainPolygon
open SigmaCapClassesProfile
open ThinPartAmbientCharts (action)
open TheoryFirst.CompactConvolution
open TwistedKernel (kernel summand)

local notation "F" => orientedFundamentalPolygon
local instance orientedAction : MulAction orientedGroup ℍ := action orientedGroup
local instance orientedIsometric : IsIsometricSMul orientedGroup ℍ := oriented_isometricSMul
local instance orientedProper : ProperlyDiscontinuousSMul orientedGroup ℍ :=
  oriented_properlyDiscontinuous
local instance orientedVolume : SMulInvariantMeasure orientedGroup ℍ volume :=
  oriented_volume_invariant
local instance orientedCount : Countable orientedGroup := oriented_countable
local instance orientedMeasurable : MeasurableConstSMul orientedGroup ℍ :=
  ⟨fun g => (oriented_measurePreserving g).measurable⟩

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem trace_product_integrable
    (χ : orientedGroup →* Matrix.unitaryGroup ι ℂ) (z w : ℍ)
    (γ η : orientedGroup) :
    IntegrableOn (fun u =>
      Matrix.trace (summand χ halfProfile z u γ * summand χ halfProfile u w (γ⁻¹ * η))) F := by
  simp_rw [trace_summand_mul_relabel]
  exact (((oriented_measurePreserving γ).integrable_comp_of_integrable
    (TheoryFirst.AbelConvolution.integrable_two_centre height_nonneg radius_pos
      z (η • w))).mul_const _).integrableOn

private theorem sum_relabel
    (χ : orientedGroup →* Matrix.unitaryGroup ι ℂ) (z w : ℍ)
    (s t : Finset orientedGroup) (γ : orientedGroup)
    (ht : ∀ δ ∈ s, γ * δ ∈ t)
    (hs : ∀ u ∈ F, ∀ δ, halfProfile (dist u (δ • w)) ≠ 0 → δ ∈ s) :
    (∑ δ ∈ s, ∫ u in F,
      Matrix.trace (summand χ halfProfile z u γ * summand χ halfProfile u w δ)) =
    ∑ η ∈ t, ∫ u in F,
      Matrix.trace (summand χ halfProfile z u γ * summand χ halfProfile u w (γ⁻¹ * η)) := by
  classical
  let f := fun η => ∫ u in F,
    Matrix.trace (summand χ halfProfile z u γ * summand χ halfProfile u w (γ⁻¹ * η))
  calc
    _ = ∑ η ∈ s.image (γ * ·), f η := by
      rw [Finset.sum_image (by intro a _ b _ h; exact mul_left_cancel h)]
      simp only [f, inv_mul_cancel_left]
    _ = _ := by
      apply Finset.sum_subset
      · intro η hη
        obtain ⟨δ, hδ, rfl⟩ := Finset.mem_image.mp hη
        exact ht δ hδ
      · intro η _ hη
        have hδ : γ⁻¹ * η ∉ s := fun hm =>
          hη (Finset.mem_image.mpr ⟨γ⁻¹ * η, hm, mul_inv_cancel_left _ _⟩)
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem (μ := volume) oriented_measurableSet] with u hu
        have hzero : halfProfile (dist u ((γ⁻¹ * η) • w)) = 0 :=
          not_not.mp (mt (hs u hu _) hδ)
        simp [f, summand, hzero]

private theorem kernel_eq_window
    (χ : orientedGroup →* Matrix.unitaryGroup ι ℂ) (a b : ℍ)
    (s : Finset orientedGroup)
    (hs : ∀ γ, halfProfile (dist a (γ • b)) ≠ 0 → γ ∈ s) :
    kernel χ halfProfile a b = ∑ γ ∈ s, summand χ halfProfile a b γ := by
  apply finsum_eq_sum_of_support_subset
  intro γ hγ
  exact hs γ (fun hz => hγ (by simp [summand, hz]))

private theorem trace_mul_eq_window
    (χ : orientedGroup →* Matrix.unitaryGroup ι ℂ) (z u w : ℍ)
    (s : Finset orientedGroup)
    (hsz : ∀ γ, halfProfile (dist z (γ • u)) ≠ 0 → γ ∈ s)
    (hsw : ∀ γ, halfProfile (dist u (γ • w)) ≠ 0 → γ ∈ s) :
    Matrix.trace (kernel χ halfProfile z u * kernel χ halfProfile u w) =
      ∑ γ ∈ s, ∑ δ ∈ s, Matrix.trace
        (summand χ halfProfile z u γ * summand χ halfProfile u w δ) := by
  rw [kernel_eq_window χ z u s hsz, kernel_eq_window χ u w s hsw, Finset.sum_mul]
  simp only [Finset.mul_sum, Matrix.trace_sum]

theorem reassemble
    (χ : orientedGroup →* Matrix.unitaryGroup ι ℂ) (z w : ℍ)
    (s t : Finset orientedGroup)
    (hsz : ∀ u ∈ F, ∀ γ, halfProfile (dist z (γ • u)) ≠ 0 → γ ∈ s)
    (hsw : ∀ u ∈ F, ∀ δ, halfProfile (dist u (δ • w)) ≠ 0 → δ ∈ s)
    (ht : ∀ γ ∈ s, ∀ δ ∈ s, γ * δ ∈ t) :
    (∫ u in F, Matrix.trace (kernel χ halfProfile z u * kernel χ halfProfile u w)) =
      ∑ η ∈ t, convolution volume halfProfile z (η • w) * Matrix.trace (χ η).val := by
  classical
  let A := fun u γ δ => Matrix.trace (summand χ halfProfile z u γ * summand χ halfProfile u w δ)
  calc
    _ = ∫ u in F, ∑ γ ∈ s, ∑ δ ∈ s, A u γ δ := by
      apply setIntegral_congr_fun oriented_measurableSet
      intro u hu
      exact trace_mul_eq_window χ z u w s (hsz u hu) (hsw u hu)
    _ = ∑ γ ∈ s, ∑ δ ∈ s, ∫ u in F, A u γ δ := by
      have hA (γ δ : orientedGroup) : IntegrableOn (fun u => A u γ δ) F := by
        simpa only [A, inv_mul_cancel_left] using trace_product_integrable χ z w γ (γ * δ)
      rw [integral_finsetSum s (fun γ _ => integrable_finsetSum s (fun δ _ => hA γ δ))]
      exact Finset.sum_congr rfl (fun γ _ => integral_finsetSum s (fun δ _ => hA γ δ))
    _ = ∑ γ ∈ s, ∑ η ∈ t, ∫ u in F, A u γ (γ⁻¹ * η) :=
      Finset.sum_congr rfl (fun γ hγ => sum_relabel χ z w s t γ (ht γ hγ) hsw)
    _ = _ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun η _ =>
        (convolution_trace_eq_finset_cells χ halfProfile oriented_measurableSet
          oriented_isFundamentalDomain s z w η hsz
          (TheoryFirst.AbelConvolution.integrable_two_centre height_nonneg radius_pos z
            (η • w))).symm)

end Bolza.SpectralTrace.SigmaCapClassesPeriodization
