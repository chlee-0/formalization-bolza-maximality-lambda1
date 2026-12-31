/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22TrialCoefficientData
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PackedResidualSum
import Bolza.KYFiniteReplay.Order22TrialResidual004
import Bolza.PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block004.Triangle
import Bolza.KYFiniteReplay.Order22TrialTableJoin
import Bolza.KYFiniteReplay.Order22TrialRun004Trapezoid0
import Bolza.KYFiniteReplay.Order22TrialRun004Trapezoid1
import Bolza.KYFiniteReplay.Order22TrialRun004Trapezoid2
import Bolza.KYFiniteReplay.Order22TrialRun004Triangle

/-! The trial bound for block 004 at replay slot 14 on the fitted rule. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialResidual004

open PaperSkeleton.IntegratedChart.LengthTaylor
open PaperSkeleton.IntegratedChart.TrialTaylor

def slot : Order22TrialCoefficientData.Slot := ⟨14, by decide +kernel⟩

private abbrev D := Order22TrialCoefficientData.data slot

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sum_check : PackedResidualSum.checkRows D rows = true := by
  decide +kernel

theorem residual_and_budget :
    PackedResidual.checkEntries D (sumAc rows) = true ∧ (sumAc rows).U ≤ D.u :=
  PackedResidualSum.checkRows_sound sum_check

end Bolza.KYFiniteReplay.Order22TrialResidual004

#print axioms Bolza.KYFiniteReplay.Order22TrialResidual004.residual_and_budget

namespace Bolza.KYFiniteReplay.Order22TrialBlock004Fitted

open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.IntegratedChart.LengthTaylor (Fit)
open PaperSkeleton.IntegratedChart.LengthTaylor.Certificate (leg)
open PaperSkeleton.IntegratedChart.LengthTaylor.Certificate.Block004 (c hpre)
open PaperSkeleton.IntegratedChart.LengthBlockEnclosure (TrialBound)
open PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes
open PaperSkeleton.IntegratedChart.TrialTaylor.Rule (center)
open Order22TrialResidual004 (slot residual_and_budget)
open Order22TrialSlot (EvaluatedRule)
open Order22TrialTableJoin (centerKey evaluated_rule_of_tables)

theorem evaluated_rule (Q : Rule 23)
    (hFit : List.Forall₂ (fun t i => Fit t (Q.nodes i) (Q.weights i)) leg
      (List.ofFn fun i : Fin 23 => i)) : EvaluatedRule slot Q := by
  have hCenter (j : Fin 3) : (![c 0, c 0, c 4] : Fin 3 → ℤ) j = center (centerKey slot j) := by
    fin_cases j <;> rfl
  exact evaluated_rule_of_tables slot Q hCenter
    (Trapezoid0.table Q.nodes_mem hFit)
    (Trapezoid1.table Q.nodes_mem hFit)
    (Trapezoid2.table Q.nodes_mem hFit)
    (Triangle.table Q.nodes_mem hFit)
    hpre
    Order22TrialRun004Trapezoid0.checkedRun
    Order22TrialRun004Trapezoid1.checkedRun
    Order22TrialRun004Trapezoid2.checkedRun
    Order22TrialRun004Triangle.checkedRun
    residual_and_budget

theorem trial_bound (Q : Rule 23)
    (hFit : List.Forall₂ (fun t i => Fit t (Q.nodes i) (Q.weights i)) leg
      (List.ofFn fun i : Fin 23 => i)) :
    TrialBound Order22PhysicalComparison.problem (Order22LengthInputs.blockAt slot) :=
  Order22TrialSlot.trial_bound slot Q (evaluated_rule Q hFit)

end Bolza.KYFiniteReplay.Order22TrialBlock004Fitted

#print axioms Bolza.KYFiniteReplay.Order22TrialBlock004Fitted.evaluated_rule
#print axioms Bolza.KYFiniteReplay.Order22TrialBlock004Fitted.trial_bound
