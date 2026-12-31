/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.SystoleTrace
import Bolza.ThinPartHyperbolicNormalForm
import Bolza.SpectralTrace.TriangleSystoleCutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
set_option autoImplicit false

namespace Bolza.SpectralTrace.ShortDisplacementMetric

open scoped UpperHalfPlane MatrixGroups
open ThinPartUniformizingAction (nativeSL2)
open ThinPartHyperbolicNormalForm (trace)
open TriangleSystoleCutoff (cosh_three_fifths_lt)

/-- The literal native metric turns the displacement cap into a strict trace cap. -/
theorem trace_lt_of_short (g : SL(2, ℝ)) (z : ℍ)
    (hz : dist z (nativeSL2 g z) ≤ 6 / 5) : |trace g| < 1 + Real.sqrt 2 := by
  have hc := SystoleTrace.trace_cosh_le g z
  change trace g ^ 2 / 2 - 1 ≤ _ at hc
  have hcosh : Real.cosh (dist z (nativeSL2 g z)) ≤ Real.cosh (2 * (3 / 5)) := by
    rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2 * (3 / 5))]
    linarith only [hz]
  rw [Real.cosh_two_mul, Real.sinh_sq] at hcosh
  have htrace : |trace g| ≤ 2 * Real.cosh (3 / 5) := by
    apply (sq_le_sq₀ (abs_nonneg _) (by linarith [Real.one_le_cosh (3 / 5)])).mp
    rw [sq_abs]
    nlinarith only [hc, hcosh]
  linarith only [htrace, cosh_three_fifths_lt]

end Bolza.SpectralTrace.ShortDisplacementMetric
