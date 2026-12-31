/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZN2Literal

namespace Bolza.KYBall.KYNativeZN2Checked18To20

open KYNativeZN2Literal
open KYNativeZN2Sample (SampleChecked)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_18 : ∀ j, SampleChecked (sampleLo 18 j) (sampleHi 18 j) 18 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_18 : RowChecked 18 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_19 : ∀ j, SampleChecked (sampleLo 19 j) (sampleHi 19 j) 19 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_19 : RowChecked 19 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_20 : ∀ j, SampleChecked (sampleLo 20 j) (sampleHi 20 j) 20 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_20 : RowChecked 20 := by
  decide +kernel

end Bolza.KYBall.KYNativeZN2Checked18To20

#print axioms Bolza.KYBall.KYNativeZN2Checked18To20.nodes_18
#print axioms Bolza.KYBall.KYNativeZN2Checked18To20.subtotal_18
#print axioms Bolza.KYBall.KYNativeZN2Checked18To20.nodes_19
#print axioms Bolza.KYBall.KYNativeZN2Checked18To20.subtotal_19
#print axioms Bolza.KYBall.KYNativeZN2Checked18To20.nodes_20
#print axioms Bolza.KYBall.KYNativeZN2Checked18To20.subtotal_20
