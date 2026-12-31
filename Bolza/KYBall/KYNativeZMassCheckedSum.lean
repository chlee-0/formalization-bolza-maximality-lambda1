/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZMassCheckedRows
import Bolza.KYBall.KYNativeZMassBoxSound

/-! Enclose the exact Gauss sum using the verified interval evaluator. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassCheckedSum

open Set

theorem values_enclosed {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ)) :
    KYNativeZMassSum.ValuesEnclosed c KYNativeZMassExport.sampleLo KYNativeZMassExport.sampleHi :=
  KYNativeZMassBoxSound.values_of_checks hc KYNativeZMassCheckedRows.all_checked

theorem exact_sum_enclosed {c : ℝ}
    (hc : c ∈ Icc (3125365948503 / 10^12 : ℝ) (3125365953051 / 10^12 : ℝ)) :
    KYNativeZMassSum.exactSum c ∈ Icc (KYNativeZMassExport.totalLo : ℝ)
      (KYNativeZMassExport.totalHi : ℝ) :=
  KYNativeZMassSum.exactSum_mem_of_export c (values_enclosed hc)

end Bolza.KYBall.KYNativeZMassCheckedSum

#print axioms Bolza.KYBall.KYNativeZMassCheckedSum.values_enclosed
#print axioms Bolza.KYBall.KYNativeZMassCheckedSum.exact_sum_enclosed
