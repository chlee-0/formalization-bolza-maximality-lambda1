/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZN2Literal

namespace Bolza.KYBall.KYNativeZN2Checked00To02

open KYNativeZN2Literal
open KYNativeZN2Sample (SampleChecked)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_00 : ∀ j, SampleChecked (sampleLo 0 j) (sampleHi 0 j) 0 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_00 : RowChecked 0 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_01 : ∀ j, SampleChecked (sampleLo 1 j) (sampleHi 1 j) 1 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_01 : RowChecked 1 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_02 : ∀ j, SampleChecked (sampleLo 2 j) (sampleHi 2 j) 2 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_02 : RowChecked 2 := by
  decide +kernel

end Bolza.KYBall.KYNativeZN2Checked00To02

#print axioms Bolza.KYBall.KYNativeZN2Checked00To02.nodes_00
#print axioms Bolza.KYBall.KYNativeZN2Checked00To02.subtotal_00
#print axioms Bolza.KYBall.KYNativeZN2Checked00To02.nodes_01
#print axioms Bolza.KYBall.KYNativeZN2Checked00To02.subtotal_01
#print axioms Bolza.KYBall.KYNativeZN2Checked00To02.nodes_02
#print axioms Bolza.KYBall.KYNativeZN2Checked00To02.subtotal_02
