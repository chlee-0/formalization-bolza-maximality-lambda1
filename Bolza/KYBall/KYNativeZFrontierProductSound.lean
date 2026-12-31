/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierArgumentSound
import Bolza.KYBall.KYNativeZFrontierDiskSound

/-! Read the product cap on the two actual disk coordinates from a checked cell. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierProductSound

open S33PsiRoundedComplex (ComplexBox)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetInputs (firstInput valid_firstInput)
open S33PsiCenteredFrontierJetAlgebra (mul valid_mul)
open KYNativeZEllipseInvJet (inv)
open KYNativeZEllipseEulerJet (lower)
open KYNativeZEllipseDisk (radicand branchC diskC)
open KYNativeZFrontierJetCheck (Limits check)
open KYNativeZFrontierGuardSound (valid_inv_of_check)
open KYNativeZFrontierArgumentSound (aJet bJet radJet denJet argJet argument_guards
  valid_den valid_a valid_b)
open KYNativeZFrontierDiskSound (diskJet reciprocalDisk valid_diskJet reciprocalDisk_eq_diskC)
open private valid_arg from Bolza.KYBall.KYNativeZFrontierArgumentSound
open private scale realInterval sqrtOK invC rootOK nonzero cap from Bolza.KYBall.KYNativeZFrontierJetCheck

theorem scale_contains {c : ℝ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ)) :
    scale.Contains c := by
  apply S33PsiDyadicRounding.contains_roundOut
  change ((3125365948503 / 10^12 : ℚ) : ℝ) ≤ c ∧
    c ≤ ((3125365953051 / 10^12 : ℚ) : ℝ)
  simpa only [Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat, Set.mem_Icc] using hc

def inverseJet (S T : ComplexBox) : Jet := inv S T (denJet S T)

def firstDiskJet (S T : ComplexBox) (L : Limits) : Jet :=
  diskJet L.euler S T (firstInput S) (aJet S T) (inverseJet S T) (argJet S T (aJet S T))

def partnerDiskJet (S T : ComplexBox) (L : Limits) : Jet :=
  diskJet L.euler S T (firstInput S) (bJet S T) (inverseJet S T) (argJet S T (bJet S T))

set_option maxHeartbeats 800000 in
-- Read only the guards and cap used by the disk product.
theorem product_guards {S T : ComplexBox} {L : Limits} (h : check S T L = true) :
    0 < scale.lo ∧ sqrtOK invC = true ∧
      rootOK (aJet S T) = true ∧ rootOK (bJet S T) = true ∧ rootOK (inverseJet S T) = true ∧
      nonzero (lower L.euler S T (argJet S T (aJet S T))) = true ∧
      nonzero (lower L.euler S T (argJet S T (bJet S T))) = true ∧
      cap S T (mul S T (firstDiskJet S T L) (partnerDiskJet S T L)) ≤ L.product ^ 2 := by
  simp only [check, Bool.and_eq_true, and_assoc] at h
  obtain ⟨_, _, hC, hInv, hA, hB, _, hDi, _, _, _, hLo, hLos, _, _, _, _, hProd, _⟩ := h
  exact ⟨of_decide_eq_true hC, hInv, hA, hB, hDi, hLo, hLos, of_decide_eq_true hProd⟩

def firstDisk (c : ℝ) (q t : ℂ) :=
  reciprocalDisk c q (1 + Complex.I * t) (1 + KYNativeZEllipseDisk.root (radicand q t))⁻¹
    (branchC q t ^ 4)

def partnerDisk (c : ℝ) (q t : ℂ) :=
  reciprocalDisk c q (1 + Complex.I * -t) (1 + KYNativeZEllipseDisk.root (radicand q t))⁻¹
    (branchC q (-t) ^ 4)

set_option maxHeartbeats 1200000 in
-- Type checking keeps the two guarded Euler jets at their literal operation order.
theorem valid_disks {S T : ComplexBox} {L : Limits} {c : ℝ} (hc : scale.Contains c)
    (h : check S T L = true) (hR₀ : 0 ≤ L.euler) (hR : L.euler < 1) :
    Valid S T (firstDisk c) (firstDiskJet S T L) ∧
    Valid S T (partnerDisk c) (partnerDiskJet S T L) := by
  obtain ⟨hRad, hDen, hE, hEs⟩ := argument_guards h
  obtain ⟨hScale, hSqrt, hA, hB, hDi, hLo, hLos, _⟩ := product_guards h
  have hQ := valid_firstInput S T
  have hDiJ := valid_inv_of_check (valid_den hRad) hDen
  have hV := valid_diskJet hc hScale hSqrt hQ (valid_a S T) hDiJ
    (valid_arg (valid_a S T) hRad hDen) hA hDi hR₀ hR hE hLo
  have hVs := valid_diskJet hc hScale hSqrt hQ (valid_b S T) hDiJ
    (valid_arg (valid_b S T) hRad hDen) hB hDi hR₀ hR hEs hLos
  change Valid S T (fun s t => firstDisk c s t) (firstDiskJet S T L) ∧
    Valid S T (fun s t => partnerDisk c s t) (partnerDiskJet S T L)
  constructor
  · simpa only [firstDisk, branchC, firstDiskJet, inverseJet] using hV
  · simpa only [partnerDisk, branchC, radicand, neg_sq, partnerDiskJet, inverseJet] using hVs

theorem firstDisk_eq {c : ℝ} {q t : ℂ} (hR : 0 < (radicand q t).re) :
    firstDisk c q t = diskC c q t := reciprocalDisk_eq_diskC c q t hR

theorem partnerDisk_eq {c : ℝ} {q t : ℂ} (hR : 0 < (radicand q t).re) :
    partnerDisk c q t = diskC c q (-t) := by
  have hNeg : 0 < (radicand q (-t)).re := by simpa only [radicand, neg_sq] using hR
  simpa only [partnerDisk, radicand, neg_sq] using reciprocalDisk_eq_diskC c q (-t) hNeg

theorem product_bound {S T : ComplexBox} {L : Limits} {c : ℝ} {q t : ℂ}
    (hc : scale.Contains c) (h : check S T L = true)
    (hE₀ : 0 ≤ L.euler) (hE : L.euler < 1) (hProd₀ : 0 ≤ L.product)
    (hq : S.Contains q) (ht : T.Contains t) (hRad : 0 < (radicand q t).re) :
    ‖diskC c q t * diskC c q (-t)‖ ≤ (L.product : ℝ) := by
  obtain ⟨hf, hg⟩ := valid_disks hc h hE₀ hE
  rw [← firstDisk_eq hRad, ← partnerDisk_eq hRad]
  exact KYNativeZFrontierCaps.norm_le (valid_mul hf hg) hq ht hProd₀ (product_guards h).2.2.2.2.2.2.2

end Bolza.KYBall.KYNativeZFrontierProductSound

#print axioms Bolza.KYBall.KYNativeZFrontierProductSound.scale_contains
#print axioms Bolza.KYBall.KYNativeZFrontierProductSound.product_guards
#print axioms Bolza.KYBall.KYNativeZFrontierProductSound.valid_disks
#print axioms Bolza.KYBall.KYNativeZFrontierProductSound.product_bound
