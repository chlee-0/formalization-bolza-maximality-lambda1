/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierGuardSound

/-! Soundness of the two Euler argument bounds from the frontier evaluator. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierArgumentSound

open S33PsiRoundedComplex (ComplexBox)
open S33PsiCenteredFrontierJet (Jet Valid)
open S33PsiCenteredFrontierJetInputs (constant firstInput secondInput valid_constant valid_firstInput valid_secondInput)
open S33PsiCenteredFrontierJetAlgebra (add mul valid_add valid_mul)
open S33PsiCenteredFrontierJetPowers (neg valid_neg)
open S33PsiCenteredFrontierJetImaginary (mulI valid_mulI)
open KYNativeZEllipseInvJet (inv)
open KYNativeZEllipseDisk (radicand branchC)
open KYNativeZFrontierJetCheck (Limits check)
open KYNativeZFrontierGuardSound (valid_root_of_check valid_inv_of_check)
open private square root rootOK nonzero eulerOK from Bolza.KYBall.KYNativeZFrontierJetCheck

private theorem valid_square {S T : ComplexBox} {f : ℂ → ℂ → ℂ} {A : Jet}
    (h : Valid S T f A) : Valid S T (fun q t => f q t ^ 2) (square S T A) := by
  simpa only [square, pow_two] using valid_mul h h

def aJet (S T : ComplexBox) : Jet := add S T (mulI (secondInput T)) (constant 1)

def bJet (S T : ComplexBox) : Jet := add S T (neg (mulI (secondInput T))) (constant 1)

def radJet (S T : ComplexBox) : Jet :=
  let p := square S T (firstInput S)
  add S T (mul S T (square S T p) (add S T (square S T (secondInput T)) (constant 1)))
    (constant 1)

def denJet (S T : ComplexBox) : Jet := add S T (root S T (radJet S T)) (constant 1)

def argJet (S T : ComplexBox) (a : Jet) : Jet :=
  let f := mul S T (square S T (firstInput S)) (inv S T (denJet S T))
  square S T (square S T (mul S T f a))

set_option maxHeartbeats 800000 in
-- The evaluator's result contains all interval guards.
theorem argument_guards {S T : ComplexBox} {L : Limits} (h : check S T L = true) :
    rootOK (radJet S T) = true ∧ nonzero (denJet S T) = true ∧
      eulerOK L.euler (argJet S T (aJet S T)) = true ∧
      eulerOK L.euler (argJet S T (bJet S T)) = true := by
  simp only [check, Bool.and_eq_true, and_assoc] at h
  obtain ⟨_, _, _, _, _, _, hRad, _, _, _, hD, _, _, _, _, hW, hWs, _⟩ := h
  exact ⟨hRad, hD, hW, hWs⟩

private theorem valid_one (S T : ComplexBox) : Valid S T (fun _ _ => (1 : ℂ)) (constant 1) := by
  simpa only [Rat.cast_one] using valid_constant S T 1

theorem valid_a (S T : ComplexBox) : Valid S T (fun _ v => 1 + Complex.I * v) (aJet S T) := by
  simpa only [aJet, add_comm (Complex.I * _) 1] using
    valid_add (valid_mulI (valid_secondInput S T)) (valid_one S T)

theorem valid_b (S T : ComplexBox) : Valid S T (fun _ v => 1 + Complex.I * -v) (bJet S T) := by
  simpa only [bJet, mul_neg, add_comm (-(Complex.I * _)) 1] using
    valid_add (valid_neg (valid_mulI (valid_secondInput S T))) (valid_one S T)

theorem valid_rad (S T : ComplexBox) : Valid S T radicand (radJet S T) := by
  have h₄ : Valid S T (fun u _ => u ^ 4) (square S T (square S T (firstInput S))) := by
    simpa only [← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using
      valid_square (valid_square (valid_firstInput S T))
  have hT₂ := valid_square (valid_secondInput S T)
  change Valid S T (fun u v => 1 + u ^ 4 * (1 + v ^ 2)) _
  simpa only [radJet, add_comm (_ ^ (2 : ℕ)) (1 : ℂ), add_comm (_ * _) (1 : ℂ)] using
    valid_add (valid_mul h₄ (valid_add hT₂ (valid_one S T))) (valid_one S T)

theorem valid_den {S T : ComplexBox} (hR : rootOK (radJet S T) = true) :
    Valid S T (fun u v => 1 + KYNativeZEllipseDisk.root (radicand u v)) (denJet S T) := by
  simpa only [denJet, add_comm (KYNativeZEllipseDisk.root _) 1] using
    valid_add (valid_root_of_check (valid_rad S T) hR) (valid_one S T)

private theorem valid_arg {S T : ComplexBox} {a : Jet} {f : ℂ → ℂ → ℂ}
    (hA : Valid S T f a)
    (hR : rootOK (radJet S T) = true) (hD : nonzero (denJet S T) = true) :
    Valid S T (fun u v => (u ^ 2 / (1 + KYNativeZEllipseDisk.root (radicand u v)) * f u v) ^ 4)
      (argJet S T a) := by
  have hBase := valid_mul (valid_square (valid_firstInput S T))
    (valid_inv_of_check (valid_den hR) hD)
  simpa only [argJet, div_eq_mul_inv, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using
    valid_square (valid_square (valid_mul hBase hA))

private theorem read_argument {S T : ComplexBox} {A : Jet} {f : ℂ → ℂ → ℂ} {q t : ℂ}
    {r : ℚ} (hf : Valid S T f A) (hOK : eulerOK r A = true)
    (hR : 0 ≤ r) (hq : S.Contains q) (ht : T.Contains t) : ‖f q t‖ ≤ (r : ℝ) := by
  simp only [eulerOK, Bool.and_eq_true, decide_eq_true_eq] at hOK
  exact S33PsiCenteredCartesian.norm_le_of_box_cap (hf.value q t hq ht) r hR hOK.1

theorem argument_bounds {S T : ComplexBox} {L : Limits} {q t : ℂ}
    (h : check S T L = true) (hR : 0 ≤ L.euler) (hq : S.Contains q) (ht : T.Contains t) :
    ‖branchC q t ^ 4‖ ≤ (L.euler : ℝ) ∧ ‖branchC q (-t) ^ 4‖ ≤ (L.euler : ℝ) := by
  obtain ⟨hRad, hDen, hW, hWs⟩ := argument_guards h
  constructor
  · simpa only [branchC] using read_argument (valid_arg (valid_a S T) hRad hDen) hW hR hq ht
  · simpa only [branchC, radicand, neg_sq] using
      read_argument (valid_arg (valid_b S T) hRad hDen) hWs hR hq ht

end Bolza.KYBall.KYNativeZFrontierArgumentSound

#print axioms Bolza.KYBall.KYNativeZFrontierArgumentSound.argument_guards
#print axioms Bolza.KYBall.KYNativeZFrontierArgumentSound.valid_rad
#print axioms Bolza.KYBall.KYNativeZFrontierArgumentSound.valid_den
#print axioms Bolza.KYBall.KYNativeZFrontierArgumentSound.argument_bounds
