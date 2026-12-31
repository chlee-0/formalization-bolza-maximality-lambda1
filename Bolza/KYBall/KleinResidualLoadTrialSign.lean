/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualProductAQ
import Bolza.KYBall.KleinResidualProductBQ

/-! The sign of `(a + √2 b) q`. With `KleinResidualMomentLookup.eval_lookup` it gives the sign of the wedge integral of
`sideLoad z * sidePolynomial`. -/

namespace Bolza.KYBall.KleinResidualLoadTrialSign

open KleinResidualIntegerMoments (IntPair)
open KleinResidualProductAQ (rationalLoadTrial)
open KleinResidualProductBQ (radicalLoadTrial)

/-- The pair of `(a + √2 b) q` in the order of `KleinResidualIntegerMoments.eval`. -/
def loadTrial : IntPair := (rationalLoadTrial.1 + 2 * radicalLoadTrial.2, rationalLoadTrial.2 + radicalLoadTrial.1)

/-- The three facts that make `loadTrial.1 + loadTrial.2 √2` negative. -/
theorem loadTrial_sign : loadTrial.1 ≤ 0 ∧ 0 ≤ loadTrial.2 ∧ 2 * loadTrial.2 ^ 2 < loadTrial.1 ^ 2 := by
  refine ⟨?_, ?_, ?_⟩ <;> decide +kernel

end Bolza.KYBall.KleinResidualLoadTrialSign

#print axioms Bolza.KYBall.KleinResidualLoadTrialSign.loadTrial_sign
