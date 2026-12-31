/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierProductSound
import Bolza.KYBall.KYNativeZFrontierDensitySound

/-! Interpret the checked density cap on the actual complex chamber density. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierDensityBound

open S33PsiRoundedComplex (ComplexBox)
open S33PsiCenteredFrontierJetInputs (constant firstInput valid_firstInput)
open S33PsiCenteredFrontierJetAlgebra (mul valid_mul)
open S33PsiCenteredFrontierJetPowers (sub)
open KYNativeZEllipseDisk (radicand branchC)
open KYNativeZEllipseEulerJet (lower)
open KYNativeZEllipseDensity (densityC)
open KYInverseSchwarzRows (lowerEuler)
open KYNativeZFrontierJetCheck (Limits check)
open KYNativeZFrontierArgumentSound (aJet bJet radJet denJet argJet argument_guards
  valid_a valid_b valid_rad valid_den)
open KYNativeZFrontierProductSound (inverseJet firstDiskJet partnerDiskJet product_guards
  firstDisk_eq partnerDisk_eq valid_disks)
open KYNativeZFrontierGuardSound (valid_root_of_check valid_inv_of_check valid_euler_of_check)
open KYNativeZFrontierDensitySound (densityDenJet densityJet valid_densityJet reciprocalDensity
  reciprocalDensity_eq_densityC)
open private valid_arg from Bolza.KYBall.KYNativeZFrontierArgumentSound
open private scale root rootOK nonzero cap from Bolza.KYBall.KYNativeZFrontierJetCheck

private def densityDen (S T : ComplexBox) (L : Limits) :=
  let w := argJet S T (aJet S T)
  let ws := argJet S T (bJet S T)
  densityDenJet S T (aJet S T) (bJet S T) (root S T (radJet S T)) w ws
    (lower L.euler S T w) (lower L.euler S T ws) (mul S T (firstDiskJet S T L) (partnerDiskJet S T L))

private def densityReadoutJet (S T : ComplexBox) (L : Limits) :=
  let w := argJet S T (aJet S T)
  let ws := argJet S T (bJet S T)
  densityJet S T (firstInput S) (inverseJet S T) (aJet S T) (bJet S T) (root S T (radJet S T)) w ws
    (lower L.euler S T w) (lower L.euler S T ws) (mul S T (firstDiskJet S T L) (partnerDiskJet S T L))

set_option maxHeartbeats 800000 in
-- Read the remaining density guards without evaluating the box operations.
private theorem density_guards {S T : ComplexBox} {L : Limits} (h : check S T L = true) :
    rootOK (sub S T (constant 1) (argJet S T (aJet S T))) = true ∧
    rootOK (sub S T (constant 1) (argJet S T (bJet S T))) = true ∧
    nonzero (densityDen S T L) = true ∧ cap S T (densityReadoutJet S T L) ≤ L.density ^ 2 := by
  simp only [check, Bool.and_eq_true, and_assoc] at h
  obtain ⟨_, _, _, _, _, _, _, _, hA, hB, _, _, _, _, hDen, _, _, _, hD, _⟩ := h
  exact ⟨hA, hB, hDen, of_decide_eq_true hD⟩

set_option maxHeartbeats 1200000 in
-- The last applications match the two disk jets and the density readout.
theorem density_bound {S T : ComplexBox} {L : Limits} {c : ℝ} {q t : ℂ}
    (hc : scale.Contains c) (h : check S T L = true)
    (hE₀ : 0 ≤ L.euler) (hE : L.euler < 1) (hD₀ : 0 ≤ L.density)
    (hq : S.Contains q) (ht : T.Contains t) (hRad : 0 < (radicand q t).re) :
    ‖densityC c q t‖ ≤ (L.density : ℝ) := by
  obtain ⟨hRadOK, hDenOK, hWOK, hWsOK⟩ := argument_guards h
  obtain ⟨hScale, _, hA, hB, _, _, _, _⟩ := product_guards h
  obtain ⟨hCut, hCutS, hDenD, hCap⟩ := density_guards h
  have hW := valid_arg (valid_a S T) hRadOK hDenOK
  have hWs := valid_arg (valid_b S T) hRadOK hDenOK
  have hN := valid_root_of_check (valid_rad S T) hRadOK
  have hDi := valid_inv_of_check (valid_den hRadOK) hDenOK
  have hH := (valid_euler_of_check hE₀ hE hW hWOK).1
  have hHs := (valid_euler_of_check hE₀ hE hWs hWsOK).1
  obtain ⟨hZ, hZs⟩ := valid_disks hc h hE₀ hE
  have hD := valid_densityJet hc hScale (valid_firstInput S T) hDi (valid_a S T)
    (valid_b S T) hN hW hWs hH hHs (valid_mul hZ hZs) hA hB hCut hCutS hDenD
  have hBound := KYNativeZFrontierCaps.norm_le hD hq ht hD₀ hCap
  have hWq : (q ^ 2 / (1 + KYNativeZEllipseDisk.root (radicand q t)) * (1 + Complex.I * t)) ^ 4 =
      branchC q t ^ 4 := rfl
  have hWsq : (q ^ 2 / (1 + KYNativeZEllipseDisk.root (radicand q t)) * (1 + Complex.I * -t)) ^ 4 =
      branchC q (-t) ^ 4 := by simp only [branchC, radicand, neg_sq]
  change ‖reciprocalDensity c q _ _ _ _ _ _ _ _
    (KYNativeZFrontierProductSound.firstDisk c q t * KYNativeZFrontierProductSound.partnerDisk c q t)‖ ≤ _ at hBound
  rw [hWq, hWsq, firstDisk_eq hRad, partnerDisk_eq hRad, reciprocalDensity_eq_densityC] at hBound
  exact hBound

end Bolza.KYBall.KYNativeZFrontierDensityBound

#print axioms Bolza.KYBall.KYNativeZFrontierDensityBound.density_bound
