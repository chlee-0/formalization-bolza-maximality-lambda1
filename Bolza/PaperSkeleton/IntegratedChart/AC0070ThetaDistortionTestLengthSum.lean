/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTestReadout

noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTestLengthSum

open KYFiniteReplay.Order22PhysicalComparison (tests)
open PaperSkeleton.Theta (Point)
open LengthMap (lengthEnergy_eq lengthSum ofLen)
open AC0070ThetaDistortionTestReadout (test_lengthEnergy)

theorem test_lengthEnergy_eq_lengthSum (p : Point) (h : ∀ i, p.lengths.val i ≤ 3.51) :
    tests.lengthEnergy p = lengthSum LengthMap.bolza (ofLen p.lengths.val p.lengths.property h) :=
  (test_lengthEnergy p).trans (lengthEnergy_eq p.lengths.val p.lengths.property h)

end Bolza.PaperSkeleton.IntegratedChart.AC0070ThetaDistortionTestLengthSum
