/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.Ac0060KyNineIntegrands.Bounds
import Bolza.KYBall.KYNativeZNineValueBounds
import Bolza.KYBall.KYNativeZDerivativeFrontierPoints

/-! Frontier bounds for the three remaining value rows. The column caps
and the unrounded field-density cap come from the same checked cells. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZNineValueFrontier

open Set
open ThinPartEllipseDomain (ellipse)
open Bolza.Ac0060KyNineIntegrands (n2C)
open Bolza.Ac0060KyNineIntegrands.Bounds (n2C_sheet_le)
open KYNativeZNineValueAnalytic (f2C sfC u2C norm_bounds_of_sheet)
open KYNativeZDerivativeFrontierPoints (PointCaps q_frontier_points t_frontier_points)
open KYNativeZFrontierJetCheck (Limits qPlus qMinus tLower tUpper)
open KYNativeZSliceArithmetic (Sheet checks tableXY tableZ qBudget tBudget
  rightQ leftQ leftT rightT rightQ_checks leftQ_checks leftT_checks rightT_checks)

def BoundsAt (M : Fin 9 → ℚ) (c : ℝ) (q t : ℂ) : Prop :=
  ‖f2C c q t‖ ≤ (M 0 : ℝ) ∧
    ‖sfC (n2C c q t) c q t‖ ≤ (M 5 : ℝ) ∧
    ‖u2C c q t‖ ≤ (M 6 : ℝ)

private theorem bounds_at {L : Limits} {S : Sheet} {M : Fin 9 → ℚ} {c : ℝ} {q t : ℂ}
    (hSheet : (checks tableXY tableZ L S M).all id = true)
    (hE : L.euler < 1) (hb : 0 ≤ S.field.branch)
    (hXY : 0 ≤ S.xy.radialPower) (hZ : 0 ≤ S.z.radialPower)
    (h : PointCaps L c q t) : BoundsAt M c q t := by
  have hN := n2C_sheet_le hSheet hb hE h.caps.density
    h.caps.product h.caps.argument h.caps.partnerArgument
  exact norm_bounds_of_sheet hSheet hXY hZ h.caps.density hN
    ⟨h.point.X.radial, h.point.X.quartic⟩
    ⟨h.point.Y.radial, h.point.Y.quartic⟩
    ⟨h.point.Z.radial, h.point.Z.quartic⟩

theorem q_frontier {c t : ℝ} {q : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (ht : t ∈ Icc (0 : ℝ) 1) (hq : q ∈ frontier (ellipse 0 1 2)) :
    BoundsAt qBudget c q t := by
  rcases q_frontier_points hc ht hq with h | h
  · exact bounds_at rightQ_checks (by norm_num [qPlus]) (by norm_num [rightQ])
      (by norm_num [rightQ]) (by norm_num [rightQ]) h
  · exact bounds_at leftQ_checks (by norm_num [qMinus]) (by norm_num [leftQ])
      (by norm_num [leftQ]) (by norm_num [leftQ]) h

theorem t_frontier {c q : ℝ} {t : ℂ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ frontier (ellipse 0 1 3)) :
    BoundsAt tBudget c q t := by
  have h := t_frontier_points hc hq ht
  by_cases hqHalf : q ≤ 1 / 2
  · rw [if_pos hqHalf] at h
    exact bounds_at leftT_checks (by norm_num [tLower]) (by norm_num [leftT])
      (by norm_num [leftT]) (by norm_num [leftT]) h
  · rw [if_neg hqHalf] at h
    exact bounds_at rightT_checks (by norm_num [tUpper]) (by norm_num [rightT])
      (by norm_num [rightT]) (by norm_num [rightT]) h

end Bolza.KYBall.KYNativeZNineValueFrontier

#print axioms Bolza.KYBall.KYNativeZNineValueFrontier.q_frontier
#print axioms Bolza.KYBall.KYNativeZNineValueFrontier.t_frontier
