/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestBolzaRowEnergy
import Bolza.SpectralTrace.TwistedKernelHermitian
import Bolza.SpectralTrace.TwistedDiagonalMatrix

/-! The trace of the diagonal kernel product in the native convolution
uses exactly the squared entrywise energy of the half-test. -/

noncomputable section

open MeasureTheory Set
open scoped UpperHalfPlane

namespace Bolza.SpectralTrace.AbelHalfTestConvolutionTrace

open AbelDistanceSupport (distanceProfile distanceProfile_compact)
open AbelTriangularHalfTest (triangular triangular_eq_zero)
open TwistedKernel (kernel)
open ThinPartAmbientCharts (action)

/-- Pointwise trace of the product of the two native kernel factors. -/
theorem trace_kernel_mul_flip {Γ ι : Type*} [Group Γ] [Fintype ι] [DecidableEq ι]
    [MulAction Γ ℍ] [IsIsometricSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ]
    (χ : Γ →* Matrix.unitaryGroup ι ℂ) {c R : ℝ} (hR : 0 ≤ R) (z w : ℍ) :
    let K := kernel χ (distanceProfile (triangular c R))
    Matrix.trace (K z w * K w z) = ((∑ i : ι, ∑ j : ι, ‖K z w i j‖ ^ 2 : ℝ) : ℂ) := by
  let k := distanceProfile (triangular c R)
  change Matrix.trace (kernel χ k z w * kernel χ k w z) =
    ((∑ i : ι, ∑ j : ι, ‖kernel χ k z w i j‖ ^ 2 : ℝ) : ℂ)
  have hcut : HasCompactSupport k := distanceProfile_compact hR (fun _ hs => triangular_eq_zero hs)
  have hreal (t : ℝ) : star (k t) = k t := by simp [k, distanceProfile]
  rw [← TwistedKernelHermitian.hermitian χ k hcut hreal z w]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.star_def, Complex.mul_conj', Complex.ofReal_sum, Complex.ofReal_pow]

/-- The diagonal trace after integrating the inner kernel product is
integrable on the same bounded region for the supplied Bolza geometry. -/
theorem integrableOn_trace_convolution_diagonal (G : WPNativeBolzaEvaluation.Geometry)
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (χ : G.group →* Matrix.unitaryGroup ι ℂ) {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R)
    (F : Set ℍ) (hF : MeasurableSet F) (o : ℍ) (B : ℝ) (hbounded : ∀ w ∈ F, dist o w ≤ B) :
    letI := action G.group
    let K := kernel χ (distanceProfile (triangular c R))
    IntegrableOn (fun z => ∫ w in F, Matrix.trace (K z w * K w z)) F := by
  letI := action G.group
  letI : IsIsometricSMul G.group ℍ := ⟨fun g => (g : ℍ ≃ᵢ ℍ).isometry⟩
  letI := Q1BDeckActionInstances.Proper.properlyDiscontinuousSMul G
  let K : ℍ → ℍ → Matrix ι ι ℂ := kernel χ (distanceProfile (triangular c R))
  have h := AbelHalfTestBolzaRowEnergy.integrableOn_matrix_row_energy G χ hc hR F hF o B hbounded
  change IntegrableOn (fun z => ∫ w in F, Matrix.trace (K z w * K w z)) F
  have hpoint (z w : ℍ) : Matrix.trace (K z w * K w z) =
      ((∑ i : ι, ∑ j : ι, ‖K z w i j‖ ^ 2 : ℝ) : ℂ) :=
    trace_kernel_mul_flip χ (c := c) hR.le z w
  simp_rw [hpoint, integral_complex_ofReal]
  exact Integrable.ofReal h

end Bolza.SpectralTrace.AbelHalfTestConvolutionTrace

#print axioms Bolza.SpectralTrace.AbelHalfTestConvolutionTrace.trace_kernel_mul_flip
#print axioms Bolza.SpectralTrace.AbelHalfTestConvolutionTrace.integrableOn_trace_convolution_diagonal
