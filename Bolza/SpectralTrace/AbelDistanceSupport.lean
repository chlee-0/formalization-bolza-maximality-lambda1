/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SpectralTrace.AbelInversionPrimitive
import Bolza.SpectralTrace.AbelInversionTest
import Bolza.SpectralTrace.AiUnfold

/-! Transfer a line-test cutoff through the inverse Abel formula to the
distance profile in the periodized kernel. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.AbelDistanceSupport

open Set
open AbelInversionBasic (phi)
open AbelInversionPrimitive (phi_eq_zero_of_le)
open AbelInversionTest (pointPairArg testQ testQ_eq_zero_of_lt)

/-- The radial profile obtained by evaluating the inverse on the point-pair
argument of a distance. -/
def distanceProfile (g : ℝ → ℝ) (s : ℝ) : ℂ :=
  (phi (testQ g) (pointPairArg s) : ℂ)

/-- The distance profile vanishes at and above the line-test cutoff. -/
theorem distanceProfile_eq_zero {g : ℝ → ℝ} {R s : ℝ} (hR : 0 ≤ R)
    (hg : ∀ t, R < |t| → g t = 0) (hs : R ≤ |s|) : distanceProfile g s = 0 := by
  have hcosh : Real.cosh R ≤ Real.cosh s :=
    Real.cosh_le_cosh.mpr (by simpa only [abs_of_nonneg hR] using hs)
  have harg : pointPairArg R ≤ pointPairArg s :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right hcosh 1) zero_le_two
  have hphi := phi_eq_zero_of_le (fun _ hw => testQ_eq_zero_of_lt hg hw) harg
  simp only [distanceProfile, hphi, Complex.ofReal_zero]

theorem distanceProfile_compact {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hg : ∀ t, R < |t| → g t = 0) : HasCompactSupport (distanceProfile g) := by
  apply HasCompactSupport.intro' (isCompact_Icc : IsCompact (Icc (-R) R)) isClosed_Icc
  intro s hs
  have hlt : R < |s| := lt_of_not_ge fun h => hs (abs_le.mp h)
  exact distanceProfile_eq_zero hR hg hlt.le

/-- A bounded region uses one finite set of group elements for every
pair of arguments of the compact distance-profile kernel. -/
theorem distanceProfile_finite_window {Γ X : Type*} [Group Γ] [MetricSpace X] [MulAction Γ X]
    [IsIsometricSMul Γ X] [ProperSpace X] [ProperlyDiscontinuousSMul Γ X]
    (F : Set X) (o : X) (B : ℝ) (hF : ∀ z ∈ F, dist o z ≤ B)
    {g : ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R) (hg : ∀ t, R < |t| → g t = 0) :
    ∃ s : Finset Γ, ∀ z ∈ F, ∀ w ∈ F, ∀ γ : Γ,
      distanceProfile g (dist z (γ • w)) ≠ 0 → γ ∈ s :=
  AiUnfold.finite_window F o B hF (distanceProfile g) (distanceProfile_compact hR hg)

end Bolza.SpectralTrace.AbelDistanceSupport

#print axioms Bolza.SpectralTrace.AbelDistanceSupport.distanceProfile_eq_zero
#print axioms Bolza.SpectralTrace.AbelDistanceSupport.distanceProfile_compact
#print axioms Bolza.SpectralTrace.AbelDistanceSupport.distanceProfile_finite_window
