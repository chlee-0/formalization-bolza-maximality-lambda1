/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.Ac0060KyNineIntegrands
import Bolza.KYBall.KYNativeZDerivativeRows

/-! The reflected field factors read out the three signed native Euler components. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZDerivativeField

open Complex Set
open scoped ComplexConjugate
open Bolza.Ac0060KyNineIntegrands (fieldFactor)
open KYNativeZDerivativeRows (fieldX fieldY fieldZ)
open KYNativeZChart (disk branch)
open KYNativeZEllipseDisk (branchC diskC)
open KYInverseSchwarzRows (lowerEuler)
open KYFrobeniusClosedField (closedEta)
open HarmonicCoordinates (numerator)
open private branch_partner from Bolza.KYBall.KYNativeZEllipseDensity

/-- The reflected scalar factor uses the same metric-defect and Euler factors
as the regular field readout on the real square. -/
theorem fieldFactor_partner_real {c q t : ℝ} (hc : 0 ≤ c)
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    fieldFactor c (q : ℂ) (-(t : ℂ)) =
      ((1 - ‖disk c q t‖ ^ 2 : ℝ) : ℂ) ^ 2 *
        conj (lowerEuler (branch q t ^ 4) ^ 4) := by
  have hW := KYNativeZShortDensity.branch_fourth_re_lt_one hq ht
  have hE : lowerEuler ((conj (branch q t)) ^ 4) = conj (lowerEuler (branch q t ^ 4)) := by
    rw [← map_pow]
    exact NativeChamberSchwarzPairedDensity.euler_conj _ _ _ (by norm_num) (by norm_num) _ hW
  simp only [fieldFactor, neg_neg, KYNativeZEllipseTrace.disk_real hc,
    KYNativeZEllipseTrace.disk_partner hc hq ht, branch_partner, hE, map_pow]
  rw [mul_comm (conj (disk c q t)), mul_conj, normSq_eq_norm_sq]
  push_cast
  rfl

/-- In the X, Y, Z order the derivative rows use precisely the signed
components of the regular Euler field. -/
theorem real_components {c q t : ℝ} (hc : 0 ≤ c)
    (hq : q ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    let b := branchC (q : ℂ) (-(t : ℂ))
    let f := fieldFactor c (q : ℂ) (-(t : ℂ))
    fieldX b f = closedEta (disk c q t) (branch q t) 0 ∧
      fieldY b f = closedEta (disk c q t) (branch q t) 1 ∧
      fieldZ b f = closedEta (disk c q t) (branch q t) 2 := by
  simp only [branch_partner, fieldFactor_partner_real hc hq ht]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [fieldX, fieldY, fieldZ, closedEta, numerator, map_mul, map_neg, map_sub, map_add, map_pow,
      map_ofNat, conj_I] <;> ring

end Bolza.KYBall.KYNativeZDerivativeField

#print axioms Bolza.KYBall.KYNativeZDerivativeField.fieldFactor_partner_real
#print axioms Bolza.KYBall.KYNativeZDerivativeField.real_components
