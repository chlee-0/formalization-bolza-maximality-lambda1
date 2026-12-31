/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.TheoryFirst.SigmaTriangularMode
import Bolza.SpectralTrace.SectorCountingRho

/-! Apply the finite Bessel pretrace bound to the two selected rho copies. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.RhoTriangularModes

open MeasureTheory
open scoped BigOperators InnerProductSpace
open SectorCountingBase (spectralParameter)
open SectorCountingSinc (testMultiplier)
open TheoryFirst.SigmaTriangularMode (transform transform_sq transform_lower)

theorem transform_lower_ten (e : ℝ) (he : e ≤ 10) :
    (683 / 800 : ℝ) ^ 4 ≤ ‖transform (spectralParameter e)‖ ^ 2 := by
  calc
    _ ≤ (testMultiplier (spectralParameter e)).re :=
      SectorCountingMultiplier.testMultiplier_ge_ten e he
    _ ≤ |(testMultiplier (spectralParameter e)).re| := le_abs_self _
    _ ≤ ‖testMultiplier (spectralParameter e)‖ := Complex.abs_re_le_norm _
    _ = _ := by rw [← transform_sq, norm_pow]

variable {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [Fintype ι]

theorem finite_transform_sum_le_row_energy {J : Type*} [Fintype J]
    (μ : Measure X) (v : J → H) (row : X → ι → H)
    (φ : J → X → EuclideanSpace ℂ ι) (e : J → ℝ)
    (hv : Orthonormal ℂ v) (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (hnorm : ∀ j, (∫ x, ‖φ j x‖ ^ 2 ∂μ) = 1)
    (hact : ∀ᵐ x ∂μ, ∀ j i, ‖inner ℂ (v j) (row x i)‖ =
      ‖transform (spectralParameter (e j)) * φ j x i‖)
    (hrow : Integrable (fun x => ∑ i, ‖row x i‖ ^ 2) μ) :
    (∑ j, ‖transform (spectralParameter (e j))‖ ^ 2) ≤
      ∫ x, ∑ i, ‖row x i‖ ^ 2 ∂μ := by
  exact AiFiniteTrace.pretrace μ v row φ (fun j => transform (spectralParameter (e j))) _
    hv hL2 hnorm hact hrow le_rfl

theorem transform_sum_le_row_energy (μ : Measure X) (v : Fin 2 → H) (row : X → ι → H)
    (φ : Fin 2 → X → EuclideanSpace ℂ ι) (e : Fin 2 → ℝ)
    (hv : Orthonormal ℂ v) (hL2 : ∀ j, MemLp (φ j) 2 μ)
    (hnorm : ∀ j, (∫ x, ‖φ j x‖ ^ 2 ∂μ) = 1)
    (hact : ∀ᵐ x ∂μ, ∀ j i, ‖inner ℂ (v j) (row x i)‖ =
      ‖transform (spectralParameter (e j)) * φ j x i‖)
    (hrow : Integrable (fun x => ∑ i, ‖row x i‖ ^ 2) μ) :
    ‖transform (spectralParameter (e 0))‖ ^ 2 + ‖transform (spectralParameter (e 1))‖ ^ 2 ≤
      ∫ x, ∑ i, ‖row x i‖ ^ 2 ∂μ := by
  simpa only [Fin.sum_univ_two] using
    finite_transform_sum_le_row_energy μ v row φ e hv hL2 hnorm hact hrow

theorem not_two_low_of_transform_sum (e : Fin 2 → ℝ) (h₁ : e 0 ≤ 4) (h₂ : e 1 ≤ 10)
    (hcap : ‖transform (spectralParameter (e 0))‖ ^ 2 +
      ‖transform (spectralParameter (e 1))‖ ^ 2 < 379 / 288) : False :=
  (not_lt_of_ge (add_le_add (transform_lower _ h₁) (transform_lower_ten _ h₂)))
    (hcap.trans SectorCountingRho.rho_rational_gap)

end Bolza.SpectralTrace.RhoTriangularModes
