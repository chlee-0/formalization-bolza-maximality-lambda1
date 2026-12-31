/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22Length000
import Bolza.KYFiniteReplay.Order22TrialCoefficientData
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PackedResidualSum
import Bolza.KYFiniteReplay.Order22TrialEvaluation
import Bolza.KYFiniteReplay.Order22TrialResidual000
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PhysicalEvaluation

/-! Apply the block 000 trial computations to replay slot 13.
The remaining certificate inputs are the checked row runs on the four
node tables of the chosen physical rule. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialResidual000

open PaperSkeleton.IntegratedChart.LengthTaylor
open PaperSkeleton.IntegratedChart.TrialTaylor

private abbrev D := Order22TrialCoefficientData.data Order22Length000.slot

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sum_check :
    PackedResidualSum.checkRows D rows = true := by
  decide +kernel

/-- The stored residuals and error budget use the same accumulator sum. -/
theorem residual_and_budget :
    PackedResidual.checkEntries D (sumAc rows) = true ∧ (sumAc rows).U ≤ D.u :=
  PackedResidualSum.checkRows_sound sum_check

end Bolza.KYFiniteReplay.Order22TrialResidual000

#print axioms Bolza.KYFiniteReplay.Order22TrialResidual000.residual_and_budget

namespace Bolza.KYFiniteReplay.Order22TrialBlock000

open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.IntegratedChart
open LengthTaylor
open LengthTaylor.Certificate.Block000 (L iD y0 y1 y2 t0 t1 t2 c rd hpre)
open Order22Length000 (slot center_indices)
open Order22TrialResidual000 (trapezoid0 trapezoid1 trapezoid2 triangle residual_and_budget)
open Order22TrialSlot (EvaluatedRule)

/-- The fitted tables and their row checks give the trial rule at slot 13. -/
theorem evaluated_rule_of_tables (Q : Rule 23)
    (hn : ∀ i, Q.nodes i ∈ Set.Icc (-1 : ℝ) 1)
    {tT0 tT1 tT2 : List (ℤ × List Nt)} {gT : List (List Nt)}
    (hT0 : TabT tT0 (LengthMap.Reduced.nT Q.nodes Q.weights 0))
    (hT1 : TabT tT1 (LengthMap.Reduced.nT Q.nodes Q.weights 1))
    (hT2 : TabT tT2 (LengthMap.Reduced.nT Q.nodes Q.weights 2))
    (hG : TabG gT (LengthMap.Reduced.nG Q.nodes Q.weights))
    (hRun0 : TrC4 0 (c 0) rd L y0 t0 tT0 trapezoid0)
    (hRun1 : TrC4 1 (c 0) rd L y1 t1 tT1 trapezoid1)
    (hRun2 : TrC4 2 (c 0) rd L y2 t2 tT2 trapezoid2)
    (hRunG : TgC4 L iD y0 y1 y2 gT triangle) : EvaluatedRule slot Q := by
  apply Order22TrialEvaluation.evaluated_rule slot Q residual_and_budget.2
  intro l hl hξ hNe hLen
  let H := Order22TrialEvaluation.model slot l hl
  have hNear (j : Fin 3) :
      LengthTaylor.Ne (![c 0, c 0, c 0] j) rd
        ((Order22LengthInputs.blockAt slot).xi l j) (H.len j) := by
    have hj := hNe j
    rw [center_indices j] at hj
    fin_cases j <;> exact hj
  exact TrialTaylor.PhysicalEvaluation.evaluatedBlock_of_tables H hn hξ hNear hLen
    hT0 hT1 hT2 hG hpre hRun0 hRun1 hRun2 hRunG residual_and_budget.1

end Bolza.KYFiniteReplay.Order22TrialBlock000

#print axioms Bolza.KYFiniteReplay.Order22TrialBlock000.evaluated_rule_of_tables
