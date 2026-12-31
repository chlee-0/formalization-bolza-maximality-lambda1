/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZN2Literal

namespace Bolza.KYBall.KYNativeZN2Checked15To17

open KYNativeZN2Literal
open KYNativeZN2Sample (SampleChecked)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_15 : ∀ j, SampleChecked (sampleLo 15 j) (sampleHi 15 j) 15 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_15 : RowChecked 15 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_16 : ∀ j, SampleChecked (sampleLo 16 j) (sampleHi 16 j) 16 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_16 : RowChecked 16 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_17 : ∀ j, SampleChecked (sampleLo 17 j) (sampleHi 17 j) 17 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_17 : RowChecked 17 := by
  decide +kernel

end Bolza.KYBall.KYNativeZN2Checked15To17

#print axioms Bolza.KYBall.KYNativeZN2Checked15To17.nodes_15
#print axioms Bolza.KYBall.KYNativeZN2Checked15To17.subtotal_15
#print axioms Bolza.KYBall.KYNativeZN2Checked15To17.nodes_16
#print axioms Bolza.KYBall.KYNativeZN2Checked15To17.subtotal_16
#print axioms Bolza.KYBall.KYNativeZN2Checked15To17.nodes_17
#print axioms Bolza.KYBall.KYNativeZN2Checked15To17.subtotal_17
