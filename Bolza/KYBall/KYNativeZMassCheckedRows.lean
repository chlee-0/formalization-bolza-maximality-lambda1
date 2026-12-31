/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Mathlib.Tactic.FinCases
import Bolza.KYBall.KYNativeZMassCheckedRows00To02
import Bolza.KYBall.KYNativeZMassCheckedRows03To05
import Bolza.KYBall.KYNativeZMassCheckedRows06To08
import Bolza.KYBall.KYNativeZMassCheckedRows09To11
import Bolza.KYBall.KYNativeZMassCheckedRows12To14
import Bolza.KYBall.KYNativeZMassCheckedRows15To17
import Bolza.KYBall.KYNativeZMassCheckedRows18To20
import Bolza.KYBall.KYNativeZMassCheckedRows21To22

/-! Exact arithmetic checks for every node of the KY mass rule. -/

namespace Bolza.KYBall.KYNativeZMassCheckedRows

open KYNativeZMassBox (SampleChecked)

theorem all_checked : ∀ i j, SampleChecked i j := by
  intro i
  fin_cases i
  · exact row_00
  · exact row_01
  · exact row_02
  · exact row_03
  · exact row_04
  · exact row_05
  · exact row_06
  · exact row_07
  · exact row_08
  · exact row_09
  · exact row_10
  · exact row_11
  · exact row_12
  · exact row_13
  · exact row_14
  · exact row_15
  · exact row_16
  · exact row_17
  · exact row_18
  · exact row_19
  · exact row_20
  · exact row_21
  · exact row_22

end Bolza.KYBall.KYNativeZMassCheckedRows

#print axioms Bolza.KYBall.KYNativeZMassCheckedRows.all_checked
