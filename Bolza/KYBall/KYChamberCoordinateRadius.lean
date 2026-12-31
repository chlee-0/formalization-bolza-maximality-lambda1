/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.ThinPartChamberTopology
import Mathlib.Tactic.Linarith

/-! The stereographic coordinate cap follows from the closed chamber walls. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYChamberCoordinateRadius

/-- Includes the boundary where the norm is maximal. -/
theorem norm_sq_le {z : ℂ} (hz : z ∈ ThinPartChamberTopology.closedRegion) :
    ‖z‖ ^ 2 ≤ 2 - Real.sqrt 3 := by
  rcases hz with ⟨hy, hyx, hwall⟩
  let t := Complex.normSq z
  change t + 2 * z.re ≤ 1 at hwall
  have hx : 0 ≤ z.re := hy.trans hyx
  have hxy : z.im ^ 2 ≤ z.re ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hyx) (add_nonneg hx hy)]
  have ht : t ≤ 2 * z.re ^ 2 := by
    rw [show t = z.re ^ 2 + z.im ^ 2 by simp [t, Complex.normSq_apply, pow_two]]
    linarith only [hxy]
  have hLeft : 0 ≤ 1 - t - 2 * z.re := by linarith only [hwall]
  have hRight : 0 ≤ 1 - t + 2 * z.re := by linarith only [hwall, hx]
  have hRoot : Real.sqrt 3 ≤ 2 - t := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by linarith only [hwall, hx], ?_⟩
    nlinarith only [mul_nonneg hLeft hRight, ht]
  rw [← Complex.normSq_eq_norm_sq]
  change t ≤ 2 - Real.sqrt 3
  linarith only [hRoot]

end Bolza.KYBall.KYChamberCoordinateRadius

#print axioms Bolza.KYBall.KYChamberCoordinateRadius.norm_sq_le
