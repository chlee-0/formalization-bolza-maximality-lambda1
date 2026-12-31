/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassAnalytic

/-! The two trial shifts and the symmetric middle-column caps under reflection. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassTrialCaps

open Complex
open scoped ComplexConjugate
open KYNativeZMassAnalytic (shift)
open KYNativeZMassComplex (turnPartner turn_partner)
open KYNativeZMassComplexTrial (klein)
open private axisParameter from Bolza.KYBall.KYNativeZMassAnalytic
open private turn from Bolza.KYBall.KYNativeZMassSum

def Caps (X K Y : ℝ) (z w : ℂ) : Prop :=
  ‖z * w‖ ≤ X ∧ ‖klein z w‖ ≤ K ∧ ‖klein w z‖ ≤ K ∧
    ‖shift z w‖ ≤ Y ∧ ‖shift (turn z) (turnPartner w)‖ ≤ Y

private theorem klein_conj (z w : ℂ) : klein (conj z) (conj w) = conj (klein z w) := by
  simp only [klein, map_div₀, map_add, map_mul, map_one, map_ofNat]

private theorem shift_conj_swap (z w : ℂ) : shift (conj w) (conj z) = conj (shift z w) := by
  simp only [shift, axisParameter, map_mul, map_add, conj_ofReal, add_comm (conj w) (conj z)]

theorem caps_conj_swap {X K Y : ℝ} {z w : ℂ} (h : Caps X K Y z w) :
    Caps X K Y (conj w) (conj z) := by
  have hTurn : turn (conj w) = conj (turnPartner w) := by
    have he := congrArg conj (turn_partner (conj w))
    simpa only [conj_conj] using he.symm
  obtain ⟨hP, hK, hKs, hS, hR⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← map_mul, norm_conj, mul_comm w z]
    exact hP
  · rw [klein_conj, norm_conj]
    exact hKs
  · rw [klein_conj, norm_conj]
    exact hK
  · rw [shift_conj_swap, norm_conj]
    exact hS
  · rw [hTurn, turn_partner, shift_conj_swap, norm_conj]
    exact hR

end Bolza.KYBall.KYNativeZMassTrialCaps

#print axioms Bolza.KYBall.KYNativeZMassTrialCaps.caps_conj_swap
