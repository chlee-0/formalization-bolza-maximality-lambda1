/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Bolza.KYBall.JoinBetaCovariance
import Bolza.KYBall.JoinChosen
import Bolza.KYBall.JoinWeightAdmission
import Bolza.KYBall.JoinTrialGram
import Bolza.KYBall.JoinLeadingAntipodal
import Bolza.KYBall.JoinLeadingMoments
import Bolza.KYBall.JoinSplitNative

noncomputable section

namespace Bolza.KYBall.JoinMember

open WPNativeBolzaEvaluation NativeRegionTwoFamily Budgets

private theorem radial_square (t : ℝ) (xh yh : Triple)
    (hu : TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1) :
    TraceQuadSlot.sq (t • T3Corrector.DT xh) + TraceQuadSlot.sq (t • T3Corrector.DT yh) = t ^ 2 := by
  calc
    _ = ∑ i : Fin 3, (((t • T3Corrector.DT xh) i) ^ 2 + ((t • T3Corrector.DT yh) i) ^ 2) :=
      (NativeFamilyDirection.split_sum _ _).symm
    _ = t ^ 2 * ∑ i : Fin 3, (xh i ^ 2 + yh i ^ 2) :=
      NativeFamilyDirection.sum_sq_scaled t xh yh
    _ = t ^ 2 := by
      rw [NativeFamilyDirection.split_sum, ← TraceQuadSlot.sq, ← TraceQuadSlot.sq, hu, mul_one]

/-- Memberwise obligations K5, K6 and K7 in the existing chart family. -/
def AnalyticBudgets (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) (R : ℝ) (P : Inputs.Frame G A) : Prop :=
  ∀ (t : ℝ) (xh yh : Triple), 0 < t → t ≤ R →
    TraceQuadSlot.sq xh + TraceQuadSlot.sq yh = 1 →
    let x := t • T3Corrector.DT xh
    let y := t • T3Corrector.DT yh
    ∀ (hs : T3NativeAnalyticInputsBoundEq.bound x y < 1) (m : MemberCover G x y hS hs)
      (forms : Surface.Forms A m),
      InnerEnergy forms P t ∧ AreaResponse m A t ∧ (AreaResponse m A t → InnerMass forms P t)

/-- The analytic obligations are read directly from the unchanged family proposition. -/
theorem analytic_budgets_of_member_lemmas (G : Geometry)
    (A : ThinPartAmbientL2.Cover G.group G.disjoint) (hS : S_B) (R : ℝ)
    (P : Inputs.Frame G A) (h : Assembly.MemberLemmas G A hS R P) :
    AnalyticBudgets G A hS R P := by
  intro t xh yh ht htR hu x y hs m forms
  obtain ⟨_, hE, hA, hM, _⟩ := h t xh yh ht htR hu hs m forms
  exact ⟨hE, hA, hM⟩

/-- The native symmetry and geometry suppliers leave exactly K5, K6 and K7. -/
theorem member_lemmas_of_upstream (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) {R : ℝ} (hR : R ≤ 3 / 10) (P : Inputs.Frame G A) (inp : Inputs.Bounds P)
    (hK : AnalyticBudgets G A hS R P) :
    Assembly.MemberLemmas G A hS R P := by
  intro t xh yh ht htR hu x y hs m forms
  have hrad := radial_square t xh yh hu
  have htCap := htR.trans hR
  have hy0 : 0 ≤ TraceQuadSlot.sq (t • T3Corrector.DT yh) :=
    Finset.sum_nonneg (fun i _ => sq_nonneg ((t • T3Corrector.DT yh) i))
  have hx : TraceQuadSlot.sq (t • T3Corrector.DT xh) ≤ 9 / 100 := by
    nlinarith only [hrad, hy0,
      mul_nonneg (sub_nonneg.mpr htCap) (show 0 ≤ 3 / 10 + t by linarith)]
  obtain ⟨hE, hA, hM⟩ := hK t xh yh ht htR hu hs m forms
  exact ⟨JoinChosen.chosen_geometry G P inp _ _ t ht.le hrad, hE, hA, hM,
    JoinLeading.weightedLeading_of_upstream P inp hS _ _ t hrad
      (JoinLeadingAntipodal.integral_eq P _ _) (JoinLeadingMoments.directionalMoments P inp),
    JoinBetaCovariance.beta_bounds P inp,
    JoinSplitNative.split_trace hS P _ _,
    JoinWeightAdmission.weight_admission_of_upstream forms P inp hx
      (fun e _ => JoinTrialGram.trial_ref_mass P _ e)⟩

/-- The exact family proposition is equivalent to its three analytic budgets in the KY ball. -/
theorem member_lemmas_iff (G : Geometry) (A : ThinPartAmbientL2.Cover G.group G.disjoint)
    (hS : S_B) {R : ℝ} (hR : R ≤ 3 / 10) (P : Inputs.Frame G A) (inp : Inputs.Bounds P) :
    Assembly.MemberLemmas G A hS R P ↔ AnalyticBudgets G A hS R P :=
  ⟨analytic_budgets_of_member_lemmas G A hS R P, member_lemmas_of_upstream G A hS hR P inp⟩

end Bolza.KYBall.JoinMember
