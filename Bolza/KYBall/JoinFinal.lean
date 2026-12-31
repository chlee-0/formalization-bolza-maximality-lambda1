/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinArithmetic
import Bolza.KYBall.JoinMember

noncomputable section

namespace Bolza.KYBall.JoinFinal

open WPNativeBolzaEvaluation

/-- The exact KY member comparison, with only the three analytic budgets
and the admitted reference and member inputs still supplied by the caller. -/
theorem decrease_of_analytic_budgets (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B)
    {R : ℝ} (hR : R ≤ 3 / 10) (inputs : Inputs.KYInputs G A)
    (hK : ∀ P : Inputs.Frame G A, Inputs.Bounds P → JoinMember.AnalyticBudgets G A hS R P) :
    Statement.KYDecrease G A hS R :=
  Assembly.decrease_of_lemmas G A hS hR inputs
    (fun P inp => JoinMember.member_lemmas_of_upstream G A hS hR P inp (hK P inp))
    JoinArithmetic.final_arithmetic

end Bolza.KYBall.JoinFinal
