/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZFrontierDensityBound
import Bolza.KYBall.KYNativeZSliceColumnTransport
import Bolza.KYBall.KYNativeZMassTrialCell

/-! Apply the checked slice budget to the actual complex mass on a certified cell. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZFrontierMassBound

open S33PsiRoundedComplex (ComplexBox)
open KYNativeZEllipseDisk (radicand diskC)
open KYNativeZMassTrialCaps (Caps)
open KYNativeZFrontierJetCheck (Limits check qPlus qMinus tLower tUpper)
open KYNativeZSliceArithmetic (Sheet checks tableXY tableZ qBudget tBudget rightQ leftQ leftT rightT
  rightQ_checks leftQ_checks leftT_checks rightT_checks)
open KYNativeZFrontierCellColumns (NonnegativeColumnLimits NonnegativeAxisLimits)
open KYNativeZMassComplex (massC)

structure LimitsNonnegative (L : Limits) : Prop where
  euler : 0 ≤ L.euler
  euler_lt_one : L.euler < 1
  density : 0 ≤ L.density
  middle : NonnegativeColumnLimits L.zAxis
  first : NonnegativeAxisLimits L.xAxis
  second : NonnegativeAxisLimits L.yAxis

private theorem qPlus_limits : LimitsNonnegative qPlus := by
  constructor <;> try norm_num [qPlus]
  all_goals constructor <;> try norm_num [qPlus]
  all_goals constructor <;> norm_num [qPlus]

private theorem qMinus_limits : LimitsNonnegative qMinus := by
  constructor <;> try norm_num [qMinus]
  all_goals constructor <;> try norm_num [qMinus]
  all_goals constructor <;> norm_num [qMinus]

private theorem tLower_limits : LimitsNonnegative tLower := by
  constructor <;> try norm_num [tLower]
  all_goals constructor <;> try norm_num [tLower]
  all_goals constructor <;> norm_num [tLower]

private theorem tUpper_limits : LimitsNonnegative tUpper := by
  constructor <;> try norm_num [tUpper]
  all_goals constructor <;> try norm_num [tUpper]
  all_goals constructor <;> norm_num [tUpper]

set_option maxHeartbeats 1000000 in
theorem mass_of_cell {c : ℝ} {q t : ℂ} {L : Limits} {S : Sheet} {M : Fin 9 → ℚ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hLimits : LimitsNonnegative L)
    (hChecks : (checks tableXY tableZ L S M).all id = true)
    (hXY : 0 ≤ S.xy.radialPower) (hZ : 0 ≤ S.z.radialPower)
    (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T L = true) :
    ‖massC c q t‖ ≤ (M 1 : ℝ) := by
  obtain ⟨Q, T, hq, ht, h⟩ := hCell
  have hScale := KYNativeZFrontierProductSound.scale_contains hc
  have hD := KYNativeZFrontierDensityBound.density_bound hScale h
    hLimits.euler hLimits.euler_lt_one hLimits.density hq ht hRad
  have hColumns := KYNativeZFrontierCellColumns.columns_of_check hScale h
    hLimits.euler hLimits.euler_lt_one hLimits.middle hLimits.first hLimits.second hq ht hRad
  obtain ⟨hX, hY, hMid⟩ := KYNativeZSliceColumnTransport.column_inputs hColumns
  exact KYNativeZSliceTrialReadout.mass_le hChecks hXY hZ hD hX hY hMid

theorem qPlus_mass {c : ℝ} {q t : ℂ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T qPlus = true) :
    ‖massC c q t‖ ≤ (qBudget 1 : ℝ) :=
  mass_of_cell hc qPlus_limits rightQ_checks (by norm_num [rightQ]) (by norm_num [rightQ]) hRad hCell

theorem qMinus_mass {c : ℝ} {q t : ℂ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T qMinus = true) :
    ‖massC c q t‖ ≤ (qBudget 1 : ℝ) :=
  mass_of_cell hc qMinus_limits leftQ_checks (by norm_num [leftQ]) (by norm_num [leftQ]) hRad hCell

theorem tLower_mass {c : ℝ} {q t : ℂ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T tLower = true) :
    ‖massC c q t‖ ≤ (tBudget 1 : ℝ) :=
  mass_of_cell hc tLower_limits leftT_checks (by norm_num [leftT]) (by norm_num [leftT]) hRad hCell

theorem tUpper_mass {c : ℝ} {q t : ℂ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T tUpper = true) :
    ‖massC c q t‖ ≤ (tBudget 1 : ℝ) :=
  mass_of_cell hc tUpper_limits rightT_checks (by norm_num [rightT]) (by norm_num [rightT]) hRad hCell

private theorem trial_of_cell {L : Limits} {c X K Y : ℝ} {q t : ℂ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hLimits : LimitsNonnegative L) (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T L = true)
    (hP : 0 ≤ L.product) (hProd : (L.product : ℝ) ≤ X)
    (hFirst : (L.zAxis.first : ℝ) ≤ K) (hPartner : (L.zAxis.partner : ℝ) ≤ K)
    (hX : (L.xAxis.shift : ℝ) ≤ Y) (hY : (L.yAxis.shift : ℝ) ≤ Y) :
    Caps X K Y (diskC c q t) (diskC c q (-t)) := by
  obtain ⟨Q, T, hq, ht, hCheck⟩ := hCell
  exact KYNativeZMassTrialCell.caps_of_check hc hCheck hq ht hRad
    hLimits.euler hLimits.euler_lt_one hP hLimits.middle hLimits.first hLimits.second
    hProd hFirst hPartner hX hY

theorem qPlus_trial {c : ℝ} {q t : ℂ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T qPlus = true) :
    Caps (1 / 5) (49 / 50) (79 / 100) (diskC c q t) (diskC c q (-t)) :=
  trial_of_cell hc qPlus_limits hRad hCell
    (by norm_num [qPlus]) (by norm_num [qPlus]) (by norm_num [qPlus])
    (by norm_num [qPlus]) (by norm_num [qPlus]) (by norm_num [qPlus])

theorem qMinus_trial {c : ℝ} {q t : ℂ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T qMinus = true) :
    Caps (1 / 5) (49 / 50) (79 / 100) (diskC c q t) (diskC c q (-t)) :=
  trial_of_cell hc qMinus_limits hRad hCell
    (by norm_num [qMinus]) (by norm_num [qMinus]) (by norm_num [qMinus])
    (by norm_num [qMinus]) (by norm_num [qMinus]) (by norm_num [qMinus])

theorem tLower_trial {c : ℝ} {q t : ℂ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T tLower = true) :
    Caps (19 / 100) (49 / 50) (4 / 5) (diskC c q t) (diskC c q (-t)) :=
  trial_of_cell hc tLower_limits hRad hCell
    (by norm_num [tLower]) (by norm_num [tLower]) (by norm_num [tLower])
    (by norm_num [tLower]) (by norm_num [tLower]) (by norm_num [tLower])

theorem tUpper_trial {c : ℝ} {q t : ℂ}
    (hc : c ∈ Set.Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12))
    (hRad : 0 < (radicand q t).re)
    (hCell : ∃ Q T : ComplexBox, Q.Contains q ∧ T.Contains t ∧ check Q T tUpper = true) :
    Caps (19 / 100) (49 / 50) (4 / 5) (diskC c q t) (diskC c q (-t)) :=
  trial_of_cell hc tUpper_limits hRad hCell
    (by norm_num [tUpper]) (by norm_num [tUpper]) (by norm_num [tUpper])
    (by norm_num [tUpper]) (by norm_num [tUpper]) (by norm_num [tUpper])

end Bolza.KYBall.KYNativeZFrontierMassBound

#print axioms Bolza.KYBall.KYNativeZFrontierMassBound.mass_of_cell
#print axioms Bolza.KYBall.KYNativeZFrontierMassBound.qPlus_mass
#print axioms Bolza.KYBall.KYNativeZFrontierMassBound.qMinus_mass
#print axioms Bolza.KYBall.KYNativeZFrontierMassBound.tLower_mass
#print axioms Bolza.KYBall.KYNativeZFrontierMassBound.tUpper_mass
#print axioms Bolza.KYBall.KYNativeZFrontierMassBound.qPlus_trial
#print axioms Bolza.KYBall.KYNativeZFrontierMassBound.qMinus_trial
#print axioms Bolza.KYBall.KYNativeZFrontierMassBound.tLower_trial
#print axioms Bolza.KYBall.KYNativeZFrontierMassBound.tUpper_trial
