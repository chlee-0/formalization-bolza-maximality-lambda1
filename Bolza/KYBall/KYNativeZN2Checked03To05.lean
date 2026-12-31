/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZN2Literal

namespace Bolza.KYBall.KYNativeZN2Checked03To05

open KYNativeZN2Literal
open KYNativeZN2Sample (SampleChecked)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_03 : ∀ j, SampleChecked (sampleLo 3 j) (sampleHi 3 j) 3 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_03 : RowChecked 3 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_04 : ∀ j, SampleChecked (sampleLo 4 j) (sampleHi 4 j) 4 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_04 : RowChecked 4 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem nodes_05 : ∀ j, SampleChecked (sampleLo 5 j) (sampleHi 5 j) 5 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
theorem subtotal_05 : RowChecked 5 := by
  decide +kernel

end Bolza.KYBall.KYNativeZN2Checked03To05

#print axioms Bolza.KYBall.KYNativeZN2Checked03To05.nodes_03
#print axioms Bolza.KYBall.KYNativeZN2Checked03To05.subtotal_03
#print axioms Bolza.KYBall.KYNativeZN2Checked03To05.nodes_04
#print axioms Bolza.KYBall.KYNativeZN2Checked03To05.subtotal_04
#print axioms Bolza.KYBall.KYNativeZN2Checked03To05.nodes_05
#print axioms Bolza.KYBall.KYNativeZN2Checked03To05.subtotal_05
