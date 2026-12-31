/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.EllipticOrbitalGeometry
import Bolza.SpectralTrace.EllipticOrbitalIdentity
import Bolza.SpectralTrace.EllipticOrbitalAbel
import Bolza.SpectralTrace.EllipticOrbitalPolar
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.EllipticOrbital

open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups
open AbelDistanceSupport AbelInversionBasic AbelInversionTest AbelInversionPrimitive
open EllipticOrbitalGeometry EllipticOrbitalAbel EllipticOrbitalPolar

/-- The orbital integral for a lift with one fixed point and trace of absolute value below two. -/
theorem elliptic_orbital {g : ℝ → ℝ} {M : ℝ} (hM : 0 < M)
    (he : g.Even) (hg : ContDiff ℝ 2 g) (hs : ∀ x, M < |x| → g x = 0)
    (A : SL(2, ℝ)) (p : ℍ) (hp : A • p = p) (hA : |trace A| < 2) :
    Integrable (fun z : ℍ => distanceProfile g (dist z (A • z))) ∧
      (∫ z : ℍ, distanceProfile g (dist z (A • z))) =
        ((∫ x in Ioi (0 : ℝ), g x * (Real.cosh (x / 2) / (Real.cosh x - alpha A)) : ℝ) : ℂ) := by
  have hQ := testQ_contDiffOn he hg
  have hS : ∀ v, pointPairArg M < v → testQ g v = 0 :=
    fun _ hv => testQ_eq_zero_of_lt hs hv
  have hcut : ∀ v, pointPairArg M < v → phi (testQ g) v = 0 :=
    fun _ hv => phi_eq_zero_of_le hS hv.le
  have hfun : (fun z : ℍ => distanceProfile g (dist z (A • z))) =
      radial p (scale A) (phi (testQ g)) := by
    funext z
    rw [distanceProfile, radial, displacement_arg hp]
  rw [hfun]
  have ha := scale_pos hA
  have hc := phi_continuousOn hQ hS
  refine ⟨radial_integrable p ha hc hcut, ?_⟩
  have hα : alpha A < 1 := by
    unfold scale at ha
    linarith
  rw [integral_radial_arg p ha hc hcut, scale, elliptic_abel hα he hg hs]

end Bolza.SpectralTrace.EllipticOrbital
