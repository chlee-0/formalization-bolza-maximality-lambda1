/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KleinResidualExactSign
import Bolza.KYBall.KleinResidualProductQQ
import Bolza.KYBall.KleinResidualProductAA
import Bolza.KYBall.KleinResidualProductBB
import Bolza.KYBall.KleinResidualProductAB

namespace Bolza.KYBall.KleinResidualExactBound

open MeasureTheory
open KleinResidualWedgeMoments (wedge)
open KleinOctagonSquare (chi)

/-- Exact squared residual comparison for the literal KY trial. -/
theorem wedge_bound :
    (∫ p in wedge chi, KleinResidualSideLoad.sideLoad (3.83888726 : ℝ) p ^ 2) ≤
      (23 / 10 ^ 16 : ℝ) * ∫ p in wedge chi, KleinResidualSideMass.sidePolynomial p ^ 2 :=
  KleinResidualExactSign.wedge_bound_of_integer_products
    KleinResidualProductQQ.checked KleinResidualProductAA.checked
    KleinResidualProductBB.checked KleinResidualProductAB.checked

end Bolza.KYBall.KleinResidualExactBound

#print axioms Bolza.KYBall.KleinResidualExactBound.wedge_bound
