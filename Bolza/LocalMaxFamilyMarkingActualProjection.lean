/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.NativeMemberActualCover

set_option autoImplicit false

namespace Bolza.LocalMaxFamilyMarkingActualProjection

open WPNativeBolzaEvaluation NativeMemberCoverBersChart
open scoped UpperHalfPlane

variable (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
  (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1)

set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
/-- The projection of the selected cover is the one passed through
`ofMRMTCover` to the native covering constructor. -/
theorem selected_projection_eq :
    (NativeMemberActualCover.selected_cover G x y hSB hs).prh =
      memberProjection G x y hSB hs := rfl

/-- The selected reparametrization lifts the identity on the underlying curve. -/
theorem selected_projection (z : ℍ) :
    (NativeMemberActualCover.selected_cover G x y hSB hs).prh
      (memberReparametrize G x y hSB hs z) = G.projection z := by
  rw [selected_projection_eq G x y hSB hs]
  let U := memberReparametrize G x y hSB hs
  change G.projection (U.symm (U z)) = G.projection z
  exact congrArg G.projection (U.symm_apply_apply z)

end Bolza.LocalMaxFamilyMarkingActualProjection
