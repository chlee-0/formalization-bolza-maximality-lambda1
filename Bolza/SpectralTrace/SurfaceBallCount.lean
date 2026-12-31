/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.HyperbolicPolarIntegral
import Bolza.SpectralTrace.AbelHalfTestUpperL2
import Bolza.SpectralTrace.BallTestMargins
import Bolza.SpectralTrace.OverlapStep
import Bolza.SpectralTrace.RhoModeRows

/-! Degree-one surface count at the scale `3/4`. The proof uses the
cap and margins, with the native kernel and transform. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.SurfaceBallCount

open GluedCurve MeasureTheory
open scoped UpperHalfPlane BigOperators Matrix
open AbelDistanceSupport (distanceProfile_eq_zero)
open AbelTriangularHalfTest (triangular_eq_zero)
open EigenfunctionMultiplierDisk (upperCoordinates)
open RhoModeAction (triangularTransform)
open SectorCountingBase (spectralParameter)
open SigmaModeDomainBase (DomainL2 halfKernelAt)

variable {Γ ι : Type*} [Group Γ] [MulAction Γ ℍ] [Fintype ι] [DecidableEq ι]
  [IsIsometricSMul Γ ℍ] [ProperlyDiscontinuousSMul Γ ℍ] [SMulInvariantMeasure Γ ℍ volume]
  [Countable Γ] (χ : Γ →* Matrix.unitaryGroup ι ℂ) (F : Set ℍ)

/-- The weight of the scale `3 / 4` is `BallTestMargins.ballWeight`. -/
theorem transform_weight (e : ℝ) :
    ‖triangularTransform (4 / 9) (3 / 2) (spectralParameter e)‖ ^ 2 = BallTestMargins.ballWeight e := by
  have h := TheoryFirst.TriangularFourier.triangular_fourier (d := 3 / 4) (by norm_num) (spectralParameter e)
  rw [show 1 / (4 * (3 / 4 : ℝ) ^ 2) = 4 / 9 by norm_num, show 2 * (3 / 4 : ℝ) = 3 / 2 by norm_num] at h
  rw [triangularTransform, h, BallTestMargins.ballWeight, spectralParameter]
  by_cases he : 1 / 4 ≤ e
  · rw [if_pos he, if_pos he]
    generalize Real.sqrt (e - 1 / 4) = y
    by_cases h0 : 3 / 4 * y = 0
    · have h1 : ((3 / 4 : ℝ) : ℂ) * (y : ℂ) = 0 := by rw [← Complex.ofReal_mul, h0, Complex.ofReal_zero]
      rw [if_pos h1, h0]
      simp
    · have h1 : ((3 / 4 : ℝ) : ℂ) * (y : ℂ) ≠ 0 := by
        rw [← Complex.ofReal_mul]
        exact Complex.ofReal_ne_zero.mpr h0
      rw [if_neg h1, Real.sinc_of_ne_zero h0, ← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_div,
        ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      ring
  · rw [if_neg he, if_neg he]
    have hy : 0 < Real.sqrt (1 / 4 - e) := Real.sqrt_pos.mpr (by linarith)
    generalize Real.sqrt (1 / 4 - e) = y at hy
    have h0 : (3 / 4 * y : ℝ) ≠ 0 := by positivity
    have h1 : ((3 / 4 : ℝ) : ℂ) * ((y : ℂ) * Complex.I) = ((3 / 4 * y : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    have h2 : ((3 / 4 * y : ℝ) : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr h0) Complex.I_ne_zero
    rw [h1, if_neg h2, Complex.sin_mul_I, mul_div_mul_right _ _ Complex.I_ne_zero, ← Complex.ofReal_sinh,
      ← Complex.ofReal_div, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    ring

/-- The row energy of degree one at the scale `3 / 4`, from the displacement. -/
theorem row_energy_degree_one (hfund : IsFundamentalDomain Γ F volume)
    (hvol : (volume : Measure ℍ).real F = 4 * Real.pi) {s : ℝ} (hs0 : 0 ≤ s) (hs : Real.cosh s = 5 + 4 * Real.sqrt 2)
    (hdisp : ∀ γ : Γ, γ ≠ 1 → ∀ x : ℍ, s ≤ dist x (γ • x)) (hι : Fintype.card ι = 1) :
    (∫ z in F, ∫ w in F, ∑ i, ∑ j, ‖halfKernelAt (4 / 9) (3 / 2) χ z w i j‖ ^ 2) ≤ 32 / 9 * Real.log 2 :=
  OverlapStep.degree_one_cap hfund hvol (fun z _ hr => KYBall.HyperbolicPolarIntegral.disk_area z hr) hs0 hs hdisp hι χ
    (AbelHalfTestUpperL2.measurable_profile (by norm_num))
    (fun t ht => distanceProfile_eq_zero (by norm_num) (fun _ h => triangular_eq_zero h) (ht.trans (le_abs_self t)))
    fun t h0 ht => congrArg (fun x : ℝ => (x : ℂ)) (AbelTriangularHalfTest.phi_eq_triangular_integral (by norm_num)
      (AbelInversionTest.pointPairArg_nonneg t)
      (OverlapStep.arg_strictMono h0 (show (0 : ℝ) ≤ 3 / 2 by norm_num) ht))

/-- On a surface of area `4 π` with the systole of the Bolza surface, the mode at zero and six more orthonormal modes with
eigenvalues at most `96 / 25` do not exist. -/
theorem no_seven_modes (hF : MeasurableSet F) (o : ℍ) (B : ℝ) (hbounded : ∀ w ∈ F, dist o w ≤ B)
    (hfund : IsFundamentalDomain Γ F volume) (hvol : (volume : Measure ℍ).real F = 4 * Real.pi)
    {s : ℝ} (hs0 : 0 ≤ s) (hs : Real.cosh s = 5 + 4 * Real.sqrt 2)
    (hdisp : ∀ γ : Γ, γ ≠ 1 → ∀ x : ℍ, s ≤ dist x (γ • x)) (hι : Fintype.card ι = 1)
    (e : Option (Fin 6) → ℝ) (he0 : e none = 0) (hlow : ∀ j, e (some j) ≤ 96 / 25)
    (v : Option (Fin 6) → DomainL2 F ι) (u : Option (Fin 6) → ℍ → ι → ℂ) (hv : Orthonormal ℂ v)
    (hχ : ∀ j γ w, u j (γ • w) = (χ γ).val *ᵥ u j w)
    (hu : ∀ j i, ContDiffOn ℝ 2 (upperCoordinates (fun w => u j w i)) UpperHalfPlane.upperHalfPlaneSet)
    (he : ∀ j i w, TauCeti.UpperHalfPlane.hyperbolicLaplacian (fun a => u j a i) w = (e j : ℂ) * u j w i)
    (hvu : ∀ j, (v j : ℍ → EuclideanSpace ℂ ι) =ᵐ[volume.restrict F] fun w => WithLp.toLp 2 (u j w)) : False := by
  have h1 := RhoModeRows.finite_transform_sum_le_at χ F (c := 4 / 9) (R := 3 / 2)
    (by norm_num) (by norm_num) hF o B hbounded hfund
    e v u hv hχ hu he hvu
  have h2 := row_energy_degree_one χ F hfund hvol hs0 hs hdisp hι
  simp only [transform_weight, Fintype.sum_option, he0] at h1
  exact absurd (h1.trans h2) (not_le.mpr (BallTestMargins.cap_lt_seven_modes (fun j => e (some j)) hlow))

end Bolza.SpectralTrace.SurfaceBallCount

#print axioms Bolza.SpectralTrace.SurfaceBallCount.transform_weight
#print axioms Bolza.SpectralTrace.SurfaceBallCount.row_energy_degree_one
#print axioms Bolza.SpectralTrace.SurfaceBallCount.no_seven_modes
