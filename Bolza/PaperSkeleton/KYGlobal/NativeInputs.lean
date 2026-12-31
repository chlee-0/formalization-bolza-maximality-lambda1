/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZQ1Bound
import Bolza.KYBall.OctagonMarkedDeveloping
import Bolza.PaperSkeleton.KYGlobal.MarkedWitness

/-! The fixed marked KY frame from the seven sum bounds. -/

set_option autoImplicit false

namespace Bolza.PaperSkeleton.KYGlobal.NativeInputs

open KYGlobal.MarkedWitness (witness)
open KYBall.MarkedFrameTypes (markedGeometry)
open KYBall.Inputs (KYInputs)

/-- The seven sum bounds supply the marked KY inputs at the fixed witness. -/
theorem inputs_of_seven_sums
    (sums : ∀ c, KYBall.KYNativeZNineSums.Scale c → KYBall.KYNativeZNineClose.SevenSums c) :
    KYInputs markedGeometry witness.cover := by
  obtain ⟨N⟩ := KYBall.OctagonMarkedDeveloping.normalization_nonempty
  obtain ⟨F, hc, hm⟩ := KYBall.OctagonMarkedDeveloping.exists_axis_comparison N
  exact KYBall.KYNativeZQ1Bound.inputs_of_checked_sums witness.cover witness.systoleInput F hc hm sums

end Bolza.PaperSkeleton.KYGlobal.NativeInputs

#print axioms Bolza.PaperSkeleton.KYGlobal.NativeInputs.inputs_of_seven_sums
