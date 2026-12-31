/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZN2Literal

namespace Bolza.KYBall.KYNativeZN2Checked06To08

open KYNativeZN2Literal
open KYNativeZN2Sample (SampleChecked)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_06 : ∀ j, SampleChecked (sampleLo 6 j) (sampleHi 6 j) 6 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_06 : RowChecked 6 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_07 : ∀ j, SampleChecked (sampleLo 7 j) (sampleHi 7 j) 7 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_07 : RowChecked 7 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_08 : ∀ j, SampleChecked (sampleLo 8 j) (sampleHi 8 j) 8 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_08 : RowChecked 8 := by
  decide +kernel

end Bolza.KYBall.KYNativeZN2Checked06To08

#print axioms Bolza.KYBall.KYNativeZN2Checked06To08.nodes_06
#print axioms Bolza.KYBall.KYNativeZN2Checked06To08.subtotal_06
#print axioms Bolza.KYBall.KYNativeZN2Checked06To08.nodes_07
#print axioms Bolza.KYBall.KYNativeZN2Checked06To08.subtotal_07
#print axioms Bolza.KYBall.KYNativeZN2Checked06To08.nodes_08
#print axioms Bolza.KYBall.KYNativeZN2Checked06To08.subtotal_08
