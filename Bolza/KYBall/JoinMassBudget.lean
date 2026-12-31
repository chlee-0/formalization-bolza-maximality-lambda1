/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinFamilyBudgets
import Bolza.KYBall.JoinMassFrame
import Bolza.KYBall.JoinMassSigns
import Bolza.KYBall.JoinMassWeights
import Bolza.KYBall.Mass

noncomputable section

namespace Bolza.KYBall.JoinMassBudget

open WPNativeBolzaEvaluation NativeRegionTwoFamily
open JoinFamilyBudgets

variable {G : Geometry} {A : ThinPartAmbientL2.Cover G.group G.disjoint}

theorem inner_mass_of_upstream
    {x y : Budgets.Triple} {hS : S_B} {hs : T3NativeAnalyticInputsBoundEq.bound x y < 1}
    {m : MemberCover G x y hS hs} (forms : Surface.Forms A m)
    (P : Inputs.Frame G A) (inp : Inputs.Bounds P) {t : ℝ} (ht : 0 < t) (htop : t ≤ 3 / 10)
    (hrad : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2)
    (hOdd : NativeEigenMaximum.AntipodalOddOnFirst G A)
    (hAlt : MassFields.AlternatingCancellation P x y) :
    Budgets.AreaResponse m A t → Budgets.InnerMass forms P t := by
  have hbase := AreaNormalizationReference.reference_area G A hS
  have harea := AreaNormalizationMember.member_area_of_reference m hbase
  exact Mass.innerMass_of_areaResponse_of_upstream forms P inp ht (by linarith only [htop])
    hrad (JoinDirection.k_le G P inp x y t ht.le hrad) hbase harea (JoinMassFrame.frame_cap P hOdd)
    (JoinMassFrame.corrector_gram P) (JoinMassSigns.even_sign_orthogonality P)
    (JoinMassWeights.harmonic_mass G x y hrad) hAlt (JoinMassWeights.even_density_cap P inp x y hrad)

def AlternatingInputs (R : ℝ) (P : Inputs.Frame G A) : Prop :=
  ∀ (t : ℝ) (xh yh : Budgets.Triple), 0 < t → t ≤ R →
    TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1 →
    MassFields.AlternatingCancellation P (t • T3Corrector.DT xh) (t • T3Corrector.DT yh)

theorem mass_budget_of_upstream (hS : S_B) {R : ℝ} (hR : R ≤ 3 / 10)
    (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (hOdd : NativeEigenMaximum.AntipodalOddOnFirst G A) (hAlt : AlternatingInputs R P) :
    MassBudget hS R P := by
  intro t xh yh ht htR hu x y hs m forms
  have hrad : TraceQuadSlot.sq x + TraceQuadSlot.sq y = t ^ 2 :=
    JoinFamilyBudgets.radial_square t xh yh hu
  exact inner_mass_of_upstream forms P inp ht (htR.trans hR) hrad hOdd (hAlt t xh yh ht htR hu)

end Bolza.KYBall.JoinMassBudget
