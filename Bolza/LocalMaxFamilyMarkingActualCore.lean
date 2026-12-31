/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.LocalMaxFamilyMarkingActualProjection
import Bolza.LocalMaxFamilyMarkingActualGerms

/-! The marking of the selected MRMT member cover. -/

set_option autoImplicit false

namespace Bolza.LocalMaxFamilyMarkingActual

open WPNativeBolzaEvaluation NativeMemberActualCover NativeMemberCoverBersChart
open LocalMaxFamilyMarking LocalMaxFamilyMarkingActualProjection LocalMaxFamilyMarkingActualGerms

/-- The selected MRMT reparametrization marks the exact selected member cover. -/
theorem marked_beltrami_lift (G : Geometry) (x y : Fin 3 → ℝ) (hSB : S_B)
    (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1) :
    MarkedBeltramiLift G (selected_cover G x y hSB hs) (memberReparametrize G x y hSB hs) :=
  { projection := selected_projection G x y hSB hs
    analytic := selected_analytic G x y hSB hs
    beltrami := selected_beltrami G x y hSB hs }

end Bolza.LocalMaxFamilyMarkingActual

#print axioms Bolza.LocalMaxFamilyMarkingActual.marked_beltrami_lift
