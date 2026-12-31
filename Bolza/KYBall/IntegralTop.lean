/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinMassBudget
import Bolza.KYBall.IntegralDiagonal
import Bolza.KYBall.IntegralMixed
import Bolza.KYBall.IntegralSquared
import Bolza.KYBall.IntegralAlternatingCross
import Bolza.KYBall.IntegralAlternatingLinear
import Bolza.KYBall.IntegralAlternatingMass

/-! Energy and alternating mass inputs for a supplied KY frame.
Both estimates use the bounds on the same frame. -/

noncomputable section

namespace Bolza.KYBall.IntegralTop

open WPNativeBolzaEvaluation JoinFamilyBudgets JoinMassBudget

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

/-- The remaining K5 inputs, on the same normalized radius and frame as the member. -/
theorem energyInputs (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    EnergyInputs (3 / 10) P := by
  intro t xh yh _ _ hu
  exact ⟨fun e => IntegralMixed.mixed P inp _ _ e, IntegralSquared.squared P inp _ _
      (JoinFamilyBudgets.radial_square t xh yh hu),
    IntegralDiagonal.corrector P inp _ _, IntegralAlternatingCross.oddCross P inp _ _,
    IntegralAlternatingLinear.oddReal P inp _ _, IntegralDiagonal.isotropic P inp _ t⟩

/-- The K7 cancellation on every normalized direction of the ball. -/
theorem alternatingInputs (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    AlternatingInputs (3 / 10) P := by
  intro t xh yh _ _ _
  exact IntegralAlternatingMass.alternating P inp _ _

end Bolza.KYBall.IntegralTop

set_option pp.fullNames true
#print axioms Bolza.KYBall.IntegralTop.energyInputs
#print axioms Bolza.KYBall.IntegralTop.alternatingInputs
#print axioms Bolza.KYBall.JoinMassBudget.mass_budget_of_upstream
