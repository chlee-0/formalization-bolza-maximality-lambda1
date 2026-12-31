/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.R2TriangleMap.TauCetiClosedDisc
public import Bolza.R2TriangleMap.Assembly

/-! Apply the established doubled-triangle assembly to the coordinate. -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace Bolza.R2TriangleMap.TauCetiR2

/-- The existing assembly yields the geometry and its deck-group inclusion. -/
theorem r2_proved : BolzaCoverUniqueness.R2 :=
  Assembly.r2_of_closedDiscCoordinate TauCetiClosedDisc.hasClosedDiscCoordinate

/-- The existing cover-uniqueness consumer of the same R2 proof. -/
theorem r_B_proved : BolzaSystoleRigidity.R_B :=
  BolzaCoverUniqueness.R_B_of_R2 r2_proved

/-- Existence of a Bolza geometry. -/
theorem u_B_proved : WPNativeBolzaEvaluation.U_B :=
  BolzaCoverUniqueness.U_B_of_R2 r2_proved

/-- The systole bound from the existing cover-uniqueness consumer. -/
theorem s_B_proved : WPNativeBolzaEvaluation.S_B :=
  BolzaCoverUniqueness.S_B_of_R2 r2_proved

end Bolza.R2TriangleMap.TauCetiR2
