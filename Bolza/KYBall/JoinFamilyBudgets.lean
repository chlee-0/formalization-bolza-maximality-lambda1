/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinFinal
import Bolza.KYBall.JoinAreaBudget
import Bolza.KYBall.JoinEnergyInputs

noncomputable section

namespace Bolza.KYBall.JoinFamilyBudgets

open WPNativeBolzaEvaluation NativeRegionTwoFamily Budgets
open scoped BigOperators

/-- The six remaining K5 integrals on each normalized radial direction. -/
def EnergyInputs {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (R : ℝ) (P : Inputs.Frame G A) : Prop :=
  ∀ (t : ℝ) (xh yh : Triple), 0 < t → t ≤ R →
    TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1 →
    JoinEnergyInputs.Remaining P (t • T3Corrector.DT xh) (t • T3Corrector.DT yh) t

/-- K7 on the same actual member. The available K6 proof is an input to K7. -/
def MassBudget {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}
    (hS : S_B) (R : ℝ) (P : Inputs.Frame G A) : Prop :=
  ∀ (t : ℝ) (xh yh : Triple), 0 < t → t ≤ R →
    TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1 →
    let x := t • T3Corrector.DT xh
    let y := t • T3Corrector.DT yh
    ∀ (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1) (m : MemberCover G x y hS hs)
      (forms : Surface.Forms A m), AreaResponse m A t → InnerMass forms P t

theorem radial_square (t : ℝ) (xh yh : Triple)
    (hu : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1) :
    TraceQuadSlot.sq (t • T3Corrector.DT xh) + TraceQuadSlot.sq (t • T3Corrector.DT yh) = t ^ 2 := by
  calc
    _ = ∑ i : Fin 3, (((t • T3Corrector.DT xh) i) ^ 2 + ((t • T3Corrector.DT yh) i) ^ 2) :=
      (NativeFamilyDirection.split_sum _ _).symm
    _ = t ^ 2 * ∑ i : Fin 3, (xh i ^ 2 + yh i ^ 2) :=
      NativeFamilyDirection.sum_sq_scaled t xh yh
    _ = t ^ 2 := by
      rw [NativeFamilyDirection.split_sum, ← TraceQuadSlot.sq, ← TraceQuadSlot.sq, hu, mul_one]

theorem analytic_budgets_of_upstream (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B)
    {R : ℝ} (hR : R ≤ 3 / 10) (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (hEnergy : EnergyInputs R P) (hMass : MassBudget hS R P) :
    JoinMember.AnalyticBudgets G A hS R P := by
  intro t xh yh ht htR hu x y hs m forms
  have hrad := radial_square t xh yh hu
  have htCap := htR.trans hR
  exact ⟨JoinEnergyInputs.inner_energy_of_upstream forms P inp ht.le htCap hrad
      (hEnergy t xh yh ht htR hu),
    JoinAreaBudget.area_response forms P inp ht htCap hrad,
    hMass t xh yh ht htR hu hs m forms⟩

theorem ky_decrease_of_upstream (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B)
    {R : ℝ} (hR : R ≤ 3 / 10) (inputs : Inputs.KYInputs G A)
    (hEnergy : ∀ P : Inputs.Frame G A, Inputs.Bounds P → EnergyInputs R P)
    (hMass : ∀ P : Inputs.Frame G A, Inputs.Bounds P → MassBudget hS R P) :
    Statement.KYDecrease G A hS R :=
  JoinFinal.decrease_of_analytic_budgets G A hS hR inputs
    (fun P inp => analytic_budgets_of_upstream G A hS hR P inp (hEnergy P inp) (hMass P inp))

end Bolza.KYBall.JoinFamilyBudgets
