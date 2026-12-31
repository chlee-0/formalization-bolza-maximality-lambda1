/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelHalfTestContinuousWeight
import Bolza.SpectralTrace.EigenfunctionMultiplierDisk

/-! Support and absolute integrability of the componentwise plane integrand. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.KernelActionUnfoldProfile

open Function MeasureTheory Metric Set
open scoped UpperHalfPlane
open AbelDistanceSupport (distanceProfile distanceProfile_eq_zero)
open AbelTriangularHalfTest (triangular triangular_eq_zero)
open EigenfunctionMultiplierDisk (upperCoordinates continuous_of_coordinates)

theorem support_profile_mul {c R : ℝ} (hR : 0 ≤ R) (z : ℍ) (f : ℍ → ℂ) :
    support (fun w => distanceProfile (triangular c R) (dist z w) * f w) ⊆ closedBall z R := by
  intro w hw
  change distanceProfile (triangular c R) (dist z w) * f w ≠ 0 at hw
  apply mem_closedBall.mpr
  by_contra hdist
  have hcut : R ≤ |dist z w| := by
    rw [abs_of_nonneg dist_nonneg, dist_comm]
    exact (lt_of_not_ge hdist).le
  exact hw (by rw [distanceProfile_eq_zero hR (fun _ hs => triangular_eq_zero hs) hcut, zero_mul])

/-- Coordinate `C²` implies continuity of the weight for the established triangular L¹ bound. -/
theorem integrable_profile_mul {c R : ℝ} (hc : 0 ≤ c) (hR : 0 < R) (z : ℍ) {f : ℍ → ℂ}
    (hf : ContDiffOn ℝ 2 (upperCoordinates f) UpperHalfPlane.upperHalfPlaneSet) :
    Integrable (fun w => distanceProfile (triangular c R) (dist z w) * f w) volume :=
  AbelHalfTestContinuousWeight.integrable_mul hc hR z (continuous_of_coordinates hf)

end Bolza.SpectralTrace.KernelActionUnfoldProfile
