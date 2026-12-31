/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZMassBox

namespace Bolza.KYBall.KYNativeZMassCheckedRows

open KYNativeZMassBox (SampleChecked)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row_12 : ∀ j, SampleChecked 12 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row_13 : ∀ j, SampleChecked 13 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row_14 : ∀ j, SampleChecked 14 j := by
  intro j
  fin_cases j <;> decide +kernel

end Bolza.KYBall.KYNativeZMassCheckedRows

#print axioms Bolza.KYBall.KYNativeZMassCheckedRows.row_12
#print axioms Bolza.KYBall.KYNativeZMassCheckedRows.row_13
#print axioms Bolza.KYBall.KYNativeZMassCheckedRows.row_14
