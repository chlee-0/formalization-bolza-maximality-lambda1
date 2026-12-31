/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060KyNineIntegrands.Bounds
import Bolza.KYBall.KYNativeZFrontierReflectedCaps
import Bolza.KYBall.KYNativeZEllipseInputs

/-! Read the n2 bounds on both frontiers and attach a Gauss slice to each analytic extension. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZN2Frontier

open Set
open Bolza.Ac0060KyNineIntegrands (n2 n2C n2C_real)
open Bolza.Ac0060KyNineIntegrands.Bounds (n2C_bound)
open ThinPartEllipseDomain (ellipse)
open KYNativeZQuadrature (Slice)
open KYNativeZFrontierJetCheck (Limits qPlus qMinus tLower tUpper)
open KYNativeZFrontierReadout (Caps)
open KYNativeZSliceArithmetic (Sheet checks merge tableXY tableZ qBudget tBudget
  rightQ leftQ leftT rightT rightQ_checks leftQ_checks leftT_checks rightT_checks)

private theorem bound_of_caps {L : Limits} {S : Sheet} {M : Fin 9 → ℚ} {c : ℝ} {q t : ℂ}
    (hSheet : (checks tableXY tableZ L S M).all id = true)
    (hb : 0 ≤ S.field.branch) (hE : L.euler < 1) (h : Caps L c q t) :
    ‖n2C c q t‖ ≤ (M 2 : ℝ) :=
  n2C_bound hSheet hb hE h.density h.product h.argument h.partnerArgument

theorem q_frontier {c t : ℝ} {q : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ frontier (ellipse 0 1 2)) :
    ‖n2C c q t‖ ≤ (qBudget 2 : ℝ) := by
  rcases KYNativeZFrontierReflectedCaps.q_slice hc ht hq with h | h
  · exact bound_of_caps rightQ_checks (by norm_num [rightQ]) (by norm_num [qPlus]) h
  · exact bound_of_caps leftQ_checks (by norm_num [leftQ]) (by norm_num [qMinus]) h

theorem t_frontier {c q : ℝ} {t : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ frontier (ellipse 0 1 3)) :
    ‖n2C c q t‖ ≤ (tBudget 2 : ℝ) := by
  have h := KYNativeZFrontierReflectedCaps.t_slice hc hq ht
  by_cases hqHalf : q ≤ 1 / 2
  · rw [if_pos hqHalf] at h
    exact bound_of_caps leftT_checks (by norm_num [leftT]) (by norm_num [tLower]) h
  · rw [if_neg hqHalf] at h
    exact bound_of_caps rightT_checks (by norm_num [rightT]) (by norm_num [tUpper]) h

def q_slice {c t : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hAnalytic : AnalyticOnNhd ℂ (fun q => n2C c q t) (ellipse 0 1 2)) :
    Slice (fun q => n2 c q t) 2 (qBudget 2 : ℝ) :=
  KYNativeZEllipseInputs.slice_of_ellipse _ _ (by norm_num)
    (fun q hq => by
      have hcLower : 3 ≤ c := (by norm_num : (3 : ℝ) ≤ 3125365948503 / 10^12).trans hc.1
      rw [n2C_real hcLower hq ht, Complex.ofReal_re])
    hAnalytic (fun _ hq => q_frontier hc ht hq)

def t_slice {c q : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1)
    (hAnalytic : AnalyticOnNhd ℂ (fun t => n2C c q t) (ellipse 0 1 3)) :
    Slice (fun t => n2 c q t) 3 (tBudget 2 : ℝ) :=
  KYNativeZEllipseInputs.slice_of_ellipse _ _ (by norm_num)
    (fun t ht => by
      have hcLower : 3 ≤ c := (by norm_num : (3 : ℝ) ≤ 3125365948503 / 10^12).trans hc.1
      rw [n2C_real hcLower hq ht, Complex.ofReal_re])
    hAnalytic (fun _ ht => t_frontier hc hq ht)

end Bolza.KYBall.KYNativeZN2Frontier

#print axioms Bolza.KYBall.KYNativeZN2Frontier.q_frontier
#print axioms Bolza.KYBall.KYNativeZN2Frontier.t_frontier
#print axioms Bolza.KYBall.KYNativeZN2Frontier.q_slice
#print axioms Bolza.KYBall.KYNativeZN2Frontier.t_slice
