/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZN2Literal

namespace Bolza.KYBall.KYNativeZN2Checked12To14

open KYNativeZN2Literal
open KYNativeZN2Sample (SampleChecked)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_12 : ∀ j, SampleChecked (sampleLo 12 j) (sampleHi 12 j) 12 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_12 : RowChecked 12 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_13 : ∀ j, SampleChecked (sampleLo 13 j) (sampleHi 13 j) 13 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_13 : RowChecked 13 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_14 : ∀ j, SampleChecked (sampleLo 14 j) (sampleHi 14 j) 14 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_14 : RowChecked 14 := by
  decide +kernel

end Bolza.KYBall.KYNativeZN2Checked12To14

#print axioms Bolza.KYBall.KYNativeZN2Checked12To14.nodes_12
#print axioms Bolza.KYBall.KYNativeZN2Checked12To14.subtotal_12
#print axioms Bolza.KYBall.KYNativeZN2Checked12To14.nodes_13
#print axioms Bolza.KYBall.KYNativeZN2Checked12To14.subtotal_13
#print axioms Bolza.KYBall.KYNativeZN2Checked12To14.nodes_14
#print axioms Bolza.KYBall.KYNativeZN2Checked12To14.subtotal_14
