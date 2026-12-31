/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060KyNineIntegrands.Bounds
import Bolza.KYBall.KYNativeZDerivativeChart
import Bolza.KYBall.KYNativeZDerivativeFrontierPoints

/-! The four derivative row bounds on the whole two ellipse frontiers. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeFrontier

open Set
open ThinPartEllipseDomain (ellipse)
open KYNativeZEllipseDisk (branchC diskC)
open KYNativeZEllipseDensity (densityC)
open KYInverseSchwarzRows (lowerEuler)
open Bolza.Ac0060KyNineIntegrands (fieldFactor)
open KYNativeZDerivativeChart (sg ru2 q1 alpha)
open KYNativeZDerivativeSheet (Rows rows_qPlus rows_qMinus rows_tLower rows_tUpper fieldFactor_le)
open KYNativeZDerivativeFrontierPoints (PointCaps q_frontier_points t_frontier_points)
open KYNativeZFrontierJetCheck (Limits qPlus qMinus tLower tUpper)
open KYNativeZSliceArithmetic (Sheet checks tableXY tableZ qBudget tBudget rightQ leftQ leftT rightT
  rightQ_checks leftQ_checks leftT_checks rightT_checks)

def BoundsAt (M : Fin 9 → ℚ) (c : ℝ) (q t : ℂ) : Prop :=
  ‖sg c q t‖ ≤ (M 4 : ℝ) ∧ ‖ru2 c q t‖ ≤ (M 7 : ℝ) ∧
    ‖q1 c q t‖ ≤ (M 8 : ℝ) ∧ ‖alpha c q t‖ ≤ (M 3 : ℝ)

private theorem bounds_at {L : Limits} {S : Sheet} {M : Fin 9 → ℚ} {c : ℝ} {q t : ℂ}
    (hSheet : (checks tableXY tableZ L S M).all id = true)
    (hE : (L.euler : ℝ) < 1) (hRows : Rows L S M) (h : PointCaps L c q t) :
    BoundsAt M c q t := by
  have hP : ‖diskC c q (-t) * diskC c q (-(-t))‖ ≤ (L.product : ℝ) := by
    simpa only [neg_neg, mul_comm] using h.caps.product
  have hF : ‖fieldFactor c q t‖ ≤ (S.field.scalar : ℝ) :=
    fieldFactor_le hSheet h.caps.product
      (Bolza.Ac0060KyNineIntegrands.Bounds.lower_norm_le h.caps.argument hE)
  have hFs : ‖fieldFactor c q (-t)‖ ≤ (S.field.scalar : ℝ) :=
    fieldFactor_le hSheet hP
      (Bolza.Ac0060KyNineIntegrands.Bounds.lower_norm_le h.caps.partnerArgument hE)
  exact hRows h.point h.caps.density h.caps.argument h.caps.partnerArgument hF hFs

theorem q_frontier {c t : ℝ} {q : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ frontier (ellipse 0 1 2)) :
    BoundsAt qBudget c q t := by
  rcases q_frontier_points hc ht hq with h | h
  · exact bounds_at rightQ_checks (by norm_num [qPlus]) rows_qPlus h
  · exact bounds_at leftQ_checks (by norm_num [qMinus]) rows_qMinus h

theorem t_frontier {c q : ℝ} {t : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ frontier (ellipse 0 1 3)) :
    BoundsAt tBudget c q t := by
  have h := t_frontier_points hc hq ht
  by_cases hqHalf : q ≤ 1 / 2
  · rw [if_pos hqHalf] at h
    exact bounds_at leftT_checks (by norm_num [tLower]) rows_tLower h
  · rw [if_neg hqHalf] at h
    exact bounds_at rightT_checks (by norm_num [tUpper]) rows_tUpper h

end Bolza.KYBall.KYNativeZDerivativeFrontier

#print axioms Bolza.KYBall.KYNativeZDerivativeFrontier.q_frontier
#print axioms Bolza.KYBall.KYNativeZDerivativeFrontier.t_frontier
