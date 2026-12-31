/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYFiniteReplay.Order22TrialEvaluation
import Bolza.PaperSkeleton.IntegratedChart.TrialTaylor.PhysicalEvaluation

/-! Connect the checked trial tables and row runs to the physical rule at
a replay slot. The row runs and residual comparison enter as premises. -/

set_option autoImplicit false

namespace Bolza.KYFiniteReplay.Order22TrialTableJoin

open KYBall.KYNativeZQuadrature (Rule)
open PaperSkeleton.IntegratedChart
open LengthTaylor
open TrialTaylor.Rule (center radius)
open Order22LengthInputs (blockAt)
open Order22BlockInputs (centerIndex)
open Order22TrialCoefficientData (Slot data)
open Order22TrialSlot (EvaluatedRule)

/-- The literal center keys in replay slot order. -/
def centerKey : Slot → Fin 3 → ℕ :=
  ![![2, 2, 2], ![1, 2, 2], ![1, 1, 2], ![1, 1, 1],
    ![0, 1, 2], ![1, 1, 3], ![0, 1, 1], ![0, 0, 2],
    ![0, 1, 3], ![1, 1, 4], ![0, 0, 1], ![0, 0, 3],
    ![0, 1, 4], ![0, 0, 0], ![0, 0, 4], ![0, 0, 5]]

theorem center_indices (i : Slot) (j : Fin 3) :
    centerIndex (blockAt i) j = centerKey i j := by
  revert i j
  decide +kernel

/-- A rule evaluation uses the same four ordered sums in the row runs and
the residual comparison. -/
theorem evaluated_rule_of_tables (i : Slot) (Q : Rule 23)
    {c : Fin 3 → ℤ} (hCenter : ∀ j, c j = center (centerKey i j))
    {L : Bl} {iD y0 y1 y2 t0 t1 t2 : Mo}
    {tT0 tT1 tT2 : List (ℤ × List Nt)} {gT : List (List Nt)}
    {S0 S1 S2 Sg : List Ac}
    (hT0 : TabT tT0 (LengthMap.Reduced.nT Q.nodes Q.weights 0))
    (hT1 : TabT tT1 (LengthMap.Reduced.nT Q.nodes Q.weights 1))
    (hT2 : TabT tT2 (LengthMap.Reduced.nT Q.nodes Q.weights 2))
    (hG : TabG gT (LengthMap.Reduced.nG Q.nodes Q.weights))
    (hPre : pre 5 (c 0) (c 1) (c 2) radius
      (fun L' iD' y' t' => bif eqMs L'.l L.l then
        eqMs [iD', y'.1, y'.2.1, y'.2.2, t'.1, t'.2.1, t'.2.2]
          [iD, y0, y1, y2, t0, t1, t2] else false) = true)
    (hRun0 : TrC4 0 (c 0) radius L y0 t0 tT0 S0)
    (hRun1 : TrC4 1 (c 1) radius L y1 t1 tT1 S1)
    (hRun2 : TrC4 2 (c 2) radius L y2 t2 tT2 S2)
    (hRunG : TgC4 L iD y0 y1 y2 gT Sg)
    (hResidual : TrialTaylor.PackedResidual.checkEntries (data i)
      (sumAc (S0 ++ (S1 ++ (S2 ++ Sg)))) = true ∧
      (sumAc (S0 ++ (S1 ++ (S2 ++ Sg)))).U ≤ (data i).u) :
    EvaluatedRule i Q := by
  apply Order22TrialEvaluation.evaluated_rule i Q hResidual.2
  intro l hl hξ hNe hLen
  let H := Order22TrialEvaluation.model i l hl
  have hNear (j : Fin 3) :
      LengthTaylor.Ne (c j) radius ((blockAt i).xi l j) (H.len j) := by
    rw [hCenter j, ← center_indices i j]
    exact hNe j
  exact TrialTaylor.PhysicalEvaluation.evaluatedBlock_of_tables H Q.nodes_mem hξ hNear hLen
    hT0 hT1 hT2 hG hPre hRun0 hRun1 hRun2 hRunG hResidual.1

end Bolza.KYFiniteReplay.Order22TrialTableJoin

#print axioms Bolza.KYFiniteReplay.Order22TrialTableJoin.center_indices
#print axioms Bolza.KYFiniteReplay.Order22TrialTableJoin.evaluated_rule_of_tables
