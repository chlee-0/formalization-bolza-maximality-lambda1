/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinFamilyBudgets
import Bolza.LocalMaxTopComposeChart

noncomputable section

namespace Bolza.KYBall.JoinTop

open WPNativeBolzaEvaluation LocalMaxTopComponents LocalMaxTop JoinFamilyBudgets

/-- A common harmonic-chart neighborhood from the KY decrease and the supplied family. -/
theorem lqual_of_upstream (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B)
    (inputs : Inputs.KYInputs G A)
    (hEnergy : ∀ P : Inputs.Frame G A, Inputs.Bounds P → EnergyInputs (3 / 10) P)
    (hMass : ∀ P : Inputs.Frame G A, Inputs.Bounds P → MassBudget hS (3 / 10) P)
    (hFamily : ∃ R : ℝ, 0 < R ∧ FamilyRealization G hS R) :
    LQual G A hS := by
  have hR : (3 / 10 : ℝ) ≤ 3 / 10 := le_rfl
  exact LocalMaxTopComposeChart.lqual_of_family_decrease G A hS hFamily
    ⟨3 / 10, by norm_num,
      Statement.coefficientDecrease_of_kyDecrease G A hS hR
        (ky_decrease_of_upstream G A hS hR inputs hEnergy hMass)⟩

end Bolza.KYBall.JoinTop
