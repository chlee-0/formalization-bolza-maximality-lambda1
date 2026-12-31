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
theorem row_09 : ∀ j, SampleChecked 9 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row_10 : ∀ j, SampleChecked 10 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row_11 : ∀ j, SampleChecked 11 j := by
  intro j
  fin_cases j <;> decide +kernel

end Bolza.KYBall.KYNativeZMassCheckedRows

#print axioms Bolza.KYBall.KYNativeZMassCheckedRows.row_09
#print axioms Bolza.KYBall.KYNativeZMassCheckedRows.row_10
#print axioms Bolza.KYBall.KYNativeZMassCheckedRows.row_11
