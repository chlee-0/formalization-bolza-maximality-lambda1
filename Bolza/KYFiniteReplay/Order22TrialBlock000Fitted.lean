/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22TrialBlock000
import Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid0
import Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid1
import Bolza.KYFiniteReplay.Order22TrialRun000Trapezoid2
import Bolza.KYFiniteReplay.Order22TrialRun000Triangle

/-! Supply all trial evaluation inputs for replay slot 13 on the fitted rule. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialBlock000Fitted

open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.IntegratedChart.LengthTaylor (Fit)
open PaperSkeleton.IntegratedChart.LengthTaylor.Certificate (leg)
open PaperSkeleton.IntegratedChart.LengthBlockEnclosure (TrialBound)
open PaperSkeleton.IntegratedChart.TrialTaylor.Certificate.SharedNodes
open Order22Length000 (slot)
open Order22TrialSlot (EvaluatedRule)

theorem evaluated_rule (Q : Rule 23)
    (hFit : List.Forall₂ (fun t i => Fit t (Q.nodes i) (Q.weights i)) leg
      (List.ofFn fun i : Fin 23 => i)) : EvaluatedRule slot Q :=
  Order22TrialBlock000.evaluated_rule_of_tables Q Q.nodes_mem
    (Trapezoid0.table Q.nodes_mem hFit)
    (Trapezoid1.table Q.nodes_mem hFit)
    (Trapezoid2.table Q.nodes_mem hFit)
    (Triangle.table Q.nodes_mem hFit)
    Order22TrialRun000Trapezoid0.checkedRun
    Order22TrialRun000Trapezoid1.checkedRun
    Order22TrialRun000Trapezoid2.checkedRun
    Order22TrialRun000Triangle.checkedRun

theorem trial_bound (Q : Rule 23)
    (hFit : List.Forall₂ (fun t i => Fit t (Q.nodes i) (Q.weights i)) leg
      (List.ofFn fun i : Fin 23 => i)) :
    TrialBound Order22PhysicalComparison.problem (Order22LengthInputs.blockAt slot) :=
  Order22TrialSlot.trial_bound slot Q (evaluated_rule Q hFit)

end Bolza.KYFiniteReplay.Order22TrialBlock000Fitted

#print axioms Bolza.KYFiniteReplay.Order22TrialBlock000Fitted.evaluated_rule
#print axioms Bolza.KYFiniteReplay.Order22TrialBlock000Fitted.trial_bound
