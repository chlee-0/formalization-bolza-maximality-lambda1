/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZN2Literal

namespace Bolza.KYBall.KYNativeZN2Checked09To11

open KYNativeZN2Literal
open KYNativeZN2Sample (SampleChecked)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_09 : ∀ j, SampleChecked (sampleLo 9 j) (sampleHi 9 j) 9 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_09 : RowChecked 9 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_10 : ∀ j, SampleChecked (sampleLo 10 j) (sampleHi 10 j) 10 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_10 : RowChecked 10 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_11 : ∀ j, SampleChecked (sampleLo 11 j) (sampleHi 11 j) 11 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_11 : RowChecked 11 := by
  decide +kernel

end Bolza.KYBall.KYNativeZN2Checked09To11

#print axioms Bolza.KYBall.KYNativeZN2Checked09To11.nodes_09
#print axioms Bolza.KYBall.KYNativeZN2Checked09To11.subtotal_09
#print axioms Bolza.KYBall.KYNativeZN2Checked09To11.nodes_10
#print axioms Bolza.KYBall.KYNativeZN2Checked09To11.subtotal_10
#print axioms Bolza.KYBall.KYNativeZN2Checked09To11.nodes_11
#print axioms Bolza.KYBall.KYNativeZN2Checked09To11.subtotal_11
