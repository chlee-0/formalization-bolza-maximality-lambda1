/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZN2Literal

namespace Bolza.KYBall.KYNativeZN2Checked21To22

open KYNativeZN2Literal
open KYNativeZN2Sample (SampleChecked)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_21 : ∀ j, SampleChecked (sampleLo 21 j) (sampleHi 21 j) 21 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_21 : RowChecked 21 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_22 : ∀ j, SampleChecked (sampleLo 22 j) (sampleHi 22 j) 22 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_22 : RowChecked 22 := by
  decide +kernel

end Bolza.KYBall.KYNativeZN2Checked21To22

#print axioms Bolza.KYBall.KYNativeZN2Checked21To22.nodes_21
#print axioms Bolza.KYBall.KYNativeZN2Checked21To22.subtotal_21
#print axioms Bolza.KYBall.KYNativeZN2Checked21To22.nodes_22
#print axioms Bolza.KYBall.KYNativeZN2Checked21To22.subtotal_22
