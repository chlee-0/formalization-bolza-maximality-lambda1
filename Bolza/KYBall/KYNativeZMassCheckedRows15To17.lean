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
theorem row_15 : ∀ j, SampleChecked 15 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row_16 : ∀ j, SampleChecked 16 j := by
  intro j
  fin_cases j <;> decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem row_17 : ∀ j, SampleChecked 17 j := by
  intro j
  fin_cases j <;> decide +kernel

end Bolza.KYBall.KYNativeZMassCheckedRows

#print axioms Bolza.KYBall.KYNativeZMassCheckedRows.row_15
#print axioms Bolza.KYBall.KYNativeZMassCheckedRows.row_16
#print axioms Bolza.KYBall.KYNativeZMassCheckedRows.row_17
