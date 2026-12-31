/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZNineSumPilot

/-! Node checks of the seven raw sums at q node 22. -/

namespace Bolza.KYBall.KYNativeZSevenNodes22

open KYNativeZNineSumPilot (checkNode)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes : ∀ j, checkNode 22 j = true := by
  intro j
  fin_cases j <;> decide +kernel

end Bolza.KYBall.KYNativeZSevenNodes22

#print axioms Bolza.KYBall.KYNativeZSevenNodes22.nodes
