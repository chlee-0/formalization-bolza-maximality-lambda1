/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.KYNativeZNineClose
import Bolza.KYBall.KYNativeZNineValueContinuity
import Bolza.KYBall.KYNativeZNineValueFrontier
import Bolza.KYBall.KYNativeZDerivativeEllipseAnalytic
import Bolza.KYBall.KYNativeZDerivativeFrontier
import Bolza.KYBall.KYNativeZDerivativeRealContinuity

/-! The continuity, analyticity and frontier bounds for the seven KY rows
on the certified scale interval. -/

noncomputable section

namespace Bolza.KYBall.KYNativeZNineRowInputs

open KYNativeZNineSums (Scale three_le)
open KYNativeZNineClose (Inputs)

theorem inputs_of_scale {c : ℝ} (hc : Scale c) : Inputs c := by
  have valueContinuous := KYNativeZNineValueContinuity.continuousOn_rows (three_le hc)
  have derivativeContinuous := KYNativeZDerivativeRealContinuity.real_rows_continuous (three_le hc)
  have valueQ := fun t ht => KYNativeZNineFieldAnalytic.q_value_rows hc (t := t) ht
  have valueT := fun q hq => KYNativeZNineFieldAnalytic.t_value_rows hc (q := q) hq
  have derivativeQ := fun t ht => KYNativeZDerivativeEllipseAnalytic.q_rows hc (t := t) ht
  have derivativeT := fun q hq => KYNativeZDerivativeEllipseAnalytic.t_rows hc (q := q) hq
  have valueQBound := fun t ht q hq => KYNativeZNineValueFrontier.q_frontier hc (t := t) (q := q) ht hq
  have valueTBound := fun q hq t ht => KYNativeZNineValueFrontier.t_frontier hc (q := q) (t := t) hq ht
  have derivativeQBound := fun t ht q hq => KYNativeZDerivativeFrontier.q_frontier hc (t := t) (q := q) ht hq
  have derivativeTBound := fun q hq t ht => KYNativeZDerivativeFrontier.t_frontier hc (q := q) (t := t) hq ht
  exact {
    F2 := ⟨valueContinuous.1,
      fun t ht => (valueQ t ht).2.1, fun q hq => (valueT q hq).2.1,
      fun t ht q hq => (valueQBound t ht q hq).1,
      fun q hq t ht => (valueTBound q hq t ht).1⟩
    alpha := ⟨derivativeContinuous.alpha,
      fun t ht => (derivativeQ t ht).alpha, fun q hq => (derivativeT q hq).alpha,
      fun t ht q hq => (derivativeQBound t ht q hq).2.2.2,
      fun q hq t ht => (derivativeTBound q hq t ht).2.2.2⟩
    SG := ⟨derivativeContinuous.sg,
      fun t ht => (derivativeQ t ht).sg, fun q hq => (derivativeT q hq).sg,
      fun t ht q hq => (derivativeQBound t ht q hq).1,
      fun q hq t ht => (derivativeTBound q hq t ht).1⟩
    SF := ⟨valueContinuous.2.1,
      fun t ht => (valueQ t ht).2.2.1, fun q hq => (valueT q hq).2.2.1,
      fun t ht q hq => (valueQBound t ht q hq).2.1,
      fun q hq t ht => (valueTBound q hq t ht).2.1⟩
    U2 := ⟨valueContinuous.2.2,
      fun t ht => (valueQ t ht).2.2.2, fun q hq => (valueT q hq).2.2.2,
      fun t ht q hq => (valueQBound t ht q hq).2.2,
      fun q hq t ht => (valueTBound q hq t ht).2.2⟩
    RU2 := ⟨derivativeContinuous.ru2,
      fun t ht => (derivativeQ t ht).ru2, fun q hq => (derivativeT q hq).ru2,
      fun t ht q hq => (derivativeQBound t ht q hq).2.1,
      fun q hq t ht => (derivativeTBound q hq t ht).2.1⟩
    Q1 := ⟨derivativeContinuous.q1,
      fun t ht => (derivativeQ t ht).q1, fun q hq => (derivativeT q hq).q1,
      fun t ht q hq => (derivativeQBound t ht q hq).2.2.1,
      fun q hq t ht => (derivativeTBound q hq t ht).2.2.1⟩
  }

end Bolza.KYBall.KYNativeZNineRowInputs

#print axioms Bolza.KYBall.KYNativeZNineRowInputs.inputs_of_scale
