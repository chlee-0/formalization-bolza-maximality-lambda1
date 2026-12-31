/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZMassSliceReadout
import Bolza.KYBall.KYNativeZSlicePolynomialBound
import Bolza.KYBall.KYNativeZSliceRadiusReadout
import Bolza.KYBall.KYNativeZSliceSheetSound

/-! Use the checked arithmetic sheet to bound the mass integrand from its three column caps. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSliceTrialReadout

open KYNativeZMassComplexTrial (radial klein angle squareTrial polynomialC)
open KYNativeZSliceArithmetic (ColumnCaps Column Sheet recentered merge checks tableXY tableZ)
open KYNativeZSliceSheetSound (TrialData)
open KYNativeZFrontierJetCheck (Limits)
open KYNativeZEllipseDisk (diskC)
open KYNativeZEllipseDensity (densityC)
open KYNativeZMassComplex (massC turnPartner)
open private translate turn from Bolza.KYBall.KYNativeZMassSum

/-- These two caps are precisely the inputs to the recentered column polynomial. -/
structure ColumnInput (L : ColumnCaps) (centre : ℚ) (z w : ℂ) : Prop where
  radial : ‖(Real.sqrt 2 : ℂ) * (1 - radial z w ^ 2) - (centre : ℂ)‖ ≤ (L.radial : ℝ)
  quartic : (‖klein z w‖ ^ 4 + ‖klein w z‖ ^ 4) / 2 ≤ (L.quartic : ℝ)

theorem trial_le {a b : ℚ} {L : ColumnCaps} {C : Column} {z w : ℂ}
    (hData : TrialData (recentered (a / b)) a b L C)
    (hPower : 0 ≤ C.radialPower) (hCentre : ((a / b : ℚ) : ℝ) ≤ Real.sqrt 2)
    (hCaps : ColumnInput L (a / b) z w) :
    ‖squareTrial z w‖ ≤ (C.trial : ℝ) ^ 2 := by
  have hR : ‖(Real.sqrt 2 : ℂ) * (1 - radial z w ^ 2) -
      ((((a / b : ℚ) : ℝ) : ℂ))‖ ≤ (L.radial : ℝ) := by
    simpa only [Complex.ofReal_ratCast] using hCaps.radial
  have hThreshold : (1 - (C.radialSq : ℝ)) * Real.sqrt 2 ≤
      ((a / b : ℚ) : ℝ) - (L.radial : ℝ) := by
    simpa only [Rat.cast_sub] using hData.radial
  have hRadial := KYNativeZSliceRadiusReadout.radial_norm_sq_le hCentre hR hThreshold
  have hAngle : ‖angle z w ^ 2 / (4 : ℂ)‖ ≤ ((L.quartic ^ 2 / 4 : ℚ) : ℝ) := by
    simpa only [angle, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using
      KYNativeZSliceRadiusReadout.angular_norm_le hCaps.quartic
  have hPoly : ‖polynomialC ((Real.sqrt 2 : ℂ) * (1 - radial z w ^ 2))
      (angle z w ^ 2 / 4)‖ ≤ (C.value : ℝ) :=
    (KYNativeZSlicePolynomialBound.norm_polynomial_le (a / b) hCaps.radial hAngle).trans
      (by exact_mod_cast hData.polynomial)
  refine KYNativeZMassSliceReadout.squareTrial_le (R := (C.radialPower : ℝ)) ?_ ?_ hRadial ?_ hPoly
  · exact_mod_cast hPower
  · exact_mod_cast hData.trial
  · exact_mod_cast hData.power

set_option maxHeartbeats 1000000 in
theorem mass_le {L : Limits} {S : Sheet} {M : Fin 9 → ℚ} {c : ℝ} {q t : ℂ}
    (hChecks : (checks tableXY tableZ L S M).all id = true)
    (hXY : 0 ≤ S.xy.radialPower) (hZ : 0 ≤ S.z.radialPower)
    (hDensity : ‖densityC c q t‖ ≤ (L.density : ℝ))
    (hX : ColumnInput (merge L).xy (17 / 20)
      (translate (diskC c q t)) (translate (diskC c q (-t))))
    (hY : ColumnInput (merge L).xy (17 / 20)
      (translate (turn (diskC c q t))) (translate (turnPartner (diskC c q (-t)))))
    (hMid : ColumnInput (merge L).z (2 / 5) (diskC c q t) (diskC c q (-t))) :
    ‖massC c q t‖ ≤ (M 1 : ℝ) := by
  obtain ⟨hDataXY, hDataZ⟩ := KYNativeZSliceSheetSound.trial_data hChecks
  have hSqrt : (1 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hCentreXY : ((17 / 20 : ℚ) : ℝ) ≤ Real.sqrt 2 :=
    (by norm_num : ((17 / 20 : ℚ) : ℝ) ≤ 1).trans hSqrt
  have hCentreZ : ((2 / 5 : ℚ) : ℝ) ≤ Real.sqrt 2 :=
    (by norm_num : ((2 / 5 : ℚ) : ℝ) ≤ 1).trans hSqrt
  have hBound := KYNativeZMassSliceReadout.mass_le hDensity
    (trial_le hDataXY hXY hCentreXY hX) (trial_le hDataXY hXY hCentreXY hY)
    (trial_le hDataZ hZ hCentreZ hMid)
  exact hBound.trans (by exact_mod_cast KYNativeZSliceSheetSound.mass_budget hChecks)

end Bolza.KYBall.KYNativeZSliceTrialReadout

#print axioms Bolza.KYBall.KYNativeZSliceTrialReadout.trial_le
#print axioms Bolza.KYBall.KYNativeZSliceTrialReadout.mass_le
