/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KleinResidualExactSign
import Bolza.KYBall.KleinResidualLoadTrialSign
import Bolza.KYBall.TrialEnergyBound

/-! Read the exact signed load–trial moment using the existing wedge
measure, moment lookup and invariant polynomial tables. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KleinResidualLoadTrialBound

open MeasureTheory
open ThinPartFermi (Plane)
open KleinOctagonSquare (chi)
open KleinResidualWedgeMoments (wedge integrableOn_wedge)
open KleinResidualInvariantJets (radial angular)
open KleinResidualPolynomialTable (Term q a b trialScale residualScale zStar)
open KleinResidualIntegerMoments (bilinear)
open KleinResidualMomentLookup (lookup commonDenominator commonDenominator_pos eval_lookup)
open KleinResidualCertificate (integral_table_product productMoment)
open TrialEnergyBound (value load_trial_nonpos)
open private continuous_table chi_pos from Bolza.KYBall.KleinResidualCertificate

local notation "poly" => KleinResidualPolynomialTable.eval

private theorem product_readout (P R : List Term)
    (hP : ∀ x ∈ P, x ∈ q ++ a ++ b) (hR : ∀ x ∈ R, x ∈ q ++ a ++ b) :
    (∫ p in wedge chi, poly P (radial p, angular p) * poly R (radial p, angular p)) =
      (chi / (commonDenominator : ℝ)) * value (bilinear lookup P R) := by
  have h := KleinResidualIntegerMoments.eval_bilinear lookup commonDenominator P R
    (fun x hx y hy => eval_lookup _ _
      (by
        have hx' := KleinResidualCheckInputs.coefficient_degree x (hP x hx)
        have hy' := KleinResidualCheckInputs.coefficient_degree y (hR y hy)
        omega))
  change value (bilinear lookup P R) =
    (commonDenominator : ℝ) * KleinResidualQuadraticMoments.eval (productMoment P R) at h
  have hD : (commonDenominator : ℝ) ≠ 0 := by exact_mod_cast commonDenominator_pos.ne'
  rw [integral_table_product, h]
  field_simp

set_option maxRecDepth 4096 in
theorem wedge_cross_nonpos :
    (∫ p in wedge chi, KleinResidualSideLoad.sideLoad (3.83888726 : ℝ) p *
      KleinResidualSideMass.sidePolynomial p) ≤ 0 := by
  let A (p : Plane) := poly a (radial p, angular p)
  let B (p : Plane) := poly b (radial p, angular p)
  let Q (p : Plane) := poly q (radial p, angular p)
  have ha := product_readout a q (fun x hx => by simp [hx]) (fun x hx => by simp [hx])
  have hb := product_readout b q (fun x hx => by simp [hx]) (fun x hx => by simp [hx])
  rw [KleinResidualProductAQ.checked] at ha
  rw [KleinResidualProductBQ.checked] at hb
  have hD : 0 < (commonDenominator : ℝ) := by exact_mod_cast commonDenominator_pos
  have hs : 0 < trialScale := by norm_num [trialScale]
  have hk : 0 < (residualScale : ℝ) * trialScale := by
    exact mul_pos (by norm_num [residualScale]) hs
  have hz : (3.83888726 : ℝ) = zStar := by norm_num [zStar]
  have iA : IntegrableOn (fun p => A p * Q p) (wedge chi) :=
    integrableOn_wedge chi_pos ((continuous_table a).mul (continuous_table q))
  have iB : IntegrableOn (fun p => B p * Q p) (wedge chi) :=
    integrableOn_wedge chi_pos ((continuous_table b).mul (continuous_table q))
  refine load_trial_nonpos (A := A) (B := B) (q := Q) hk hs (div_pos chi_pos hD)
    (fun p => ?_) (fun p => ?_) iA iB ha hb ?_
  · dsimp only [A, B]
    rw [hz, KleinResidualInvariantLoad.sideLoad_eq, KleinResidualPolynomialTable.eval_a,
      KleinResidualPolynomialTable.eval_b]
    unfold KleinResidualInvariantOperators.invariants
    ring
  · exact (KleinResidualPolynomialTable.eval_q (radial p, angular p)).symm
  · obtain ⟨h₁, h₂, h₃⟩ := KleinResidualLoadTrialSign.loadTrial_sign
    exact TrialEnergyBound.value_neg h₁ h₂ h₃

end Bolza.KYBall.KleinResidualLoadTrialBound

#print axioms Bolza.KYBall.KleinResidualLoadTrialBound.wedge_cross_nonpos
