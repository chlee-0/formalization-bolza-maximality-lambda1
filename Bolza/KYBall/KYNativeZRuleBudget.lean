/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZQuadrature
import Mathlib.Tactic.NormNum

/-! Error budgets for the exact 23 by 11 rule, in the full-surface normalization.
The supplied ellipse bounds and finite sum enclosures are separate inputs. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZRuleBudget

open KYNativeZQuadrature (sliceError)

/-- Combine the analytic rule error with the finite evaluation error. -/
theorem raw_deviation_of {raw sum centre Mq Mt tolerance bound : ℝ}
    (hRule : |raw - sum| ≤ sliceError 23 2 Mq + sliceError 11 3 Mt)
    (hSum : |sum - centre| ≤ tolerance)
    (hBudget : sliceError 23 2 Mq + sliceError 11 3 Mt + tolerance ≤ bound) :
    |raw - centre| ≤ bound :=
  (abs_sub_le raw sum centre).trans ((add_le_add hRule hSum).trans hBudget)

theorem raw_deviation {raw sum centre Mq Mt bound : ℝ}
    (hRule : |raw - sum| ≤ sliceError 23 2 Mq + sliceError 11 3 Mt)
    (hSum : |sum - centre| ≤ 1 / 20000)
    (hBudget : sliceError 23 2 Mq + sliceError 11 3 Mt + 1 / 20000 ≤ bound) :
    |raw - centre| ≤ bound :=
  raw_deviation_of hRule hSum hBudget

/-- The combined budgets from the supplied frontier bounds, in row
order F2, m2, n2, alpha, SG, SF, U2, RU2, Q1. -/
theorem rule_budgets :
    sliceError 23 2 3591000 + sliceError 11 3 27950 + 1 / 20000 ≤ 0.00005229 ∧
    sliceError 23 2 3573 + sliceError 11 3 352.5 + 1 / 20000 ≤ 0.0000500272 ∧
    sliceError 23 2 122.2 + sliceError 11 3 214.9 + 1 / 20000 ≤ 0.0000500165 ∧
    sliceError 23 2 36820000 + sliceError 11 3 1302000 + 1 / 20000 ≤ 0.000152 ∧
    sliceError 23 2 657300000 + sliceError 11 3 14280000 + 1 / 20000 ≤ 0.00117 ∧
    sliceError 23 2 122800 + sliceError 11 3 17040 + 1 / 20000 ≤ 0.00005131 ∧
    sliceError 23 2 1798000 + sliceError 11 3 12810 + 1 / 20000 ≤ 0.00005106 ∧
    sliceError 23 2 39360000000 + sliceError 11 3 35860000 + 1 / 20000 ≤ 0.00439 ∧
    sliceError 23 2 1557000000 + sliceError 11 3 14800000 + 1 / 20000 ≤ 0.00125 := by
  norm_num [sliceError]

/-- Budgets for the wider finite tables in row order alpha, SG, RU2, Q1.
The ellipse suprema are the same as in `rule_budgets`. -/
theorem wide_rule_budgets :
    sliceError 23 2 36820000 + sliceError 11 3 1302000 + 1 / 5000 ≤ 0.000302 ∧
    sliceError 23 2 657300000 + sliceError 11 3 14280000 + 1 / 2000 ≤ 0.00162 ∧
    sliceError 23 2 39360000000 + sliceError 11 3 35860000 + 1 / 2000 ≤ 0.00484 ∧
    sliceError 23 2 1557000000 + sliceError 11 3 14800000 + 1 / 2000 ≤ 0.0017 := by
  norm_num [sliceError]

end Bolza.KYBall.KYNativeZRuleBudget

#print axioms Bolza.KYBall.KYNativeZRuleBudget.raw_deviation
#print axioms Bolza.KYBall.KYNativeZRuleBudget.rule_budgets
#print axioms Bolza.KYBall.KYNativeZRuleBudget.raw_deviation_of
#print axioms Bolza.KYBall.KYNativeZRuleBudget.wide_rule_budgets
