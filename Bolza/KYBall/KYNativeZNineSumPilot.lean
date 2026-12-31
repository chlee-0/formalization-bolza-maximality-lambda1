/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNineSums
import Bolza.KYBall.KYNativeZSumTables
import Bolza.KYBall.KYNativeZN2Literal

/-! Replay of three node checks from the quadrature computation.
The same literal rows are shared by each check. -/

namespace Bolza.KYBall.KYNativeZNineSumPilot

open KYNativeZNineSums (SevenTables nodeCheck samples)
open KYNativeZMassExport (sampleNumerators)
open KYNativeZSumTables (F2 alpha SG SF U2 RU2 Q1)

def tables : SevenTables := ⟨F2, alpha, SG, SF, U2, RU2, Q1⟩

set_option maxRecDepth 8192 in
theorem tables_checked : tables.Checked := by
  refine ⟨⟨KYNativeZSumTables.F2_checked, ?_⟩, ⟨KYNativeZSumTables.alpha_checked, ?_⟩,
    ⟨KYNativeZSumTables.SG_checked, ?_⟩, ⟨KYNativeZSumTables.SF_checked, ?_⟩,
    ⟨KYNativeZSumTables.U2_checked, ?_⟩, ⟨KYNativeZSumTables.RU2_checked, ?_⟩,
    ⟨KYNativeZSumTables.Q1_checked, ?_⟩⟩
  all_goals constructor <;> decide +kernel

def checkNode (i : Fin 23) (j : Fin 11) : Bool :=
  nodeCheck i j (samples tables sampleNumerators KYNativeZN2Literal.samples i j)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_0_0 : checkNode 0 0 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_11_5 : checkNode 11 5 = true := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem node_22_10 : checkNode 22 10 = true := by decide +kernel

end Bolza.KYBall.KYNativeZNineSumPilot

#print axioms Bolza.KYBall.KYNativeZNineSumPilot.tables_checked
#print axioms Bolza.KYBall.KYNativeZNineSumPilot.node_0_0
#print axioms Bolza.KYBall.KYNativeZNineSumPilot.node_11_5
#print axioms Bolza.KYBall.KYNativeZNineSumPilot.node_22_10
