/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZMassSum
import Bolza.KYBall.KYNativeZMassTranslate
import Bolza.KYBall.KYNativeZMassRealGeometry

/-! Read the three literal mass columns using the same real Klein point. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZMassColumns

open scoped BigOperators
open ThinPartFermi (Plane)
open KleinDiskCoframe (diskToKlein)
open OctagonTrialColumns (column swapZX swapXY trialZ trialZ_eq_polynomial)
open KYNativeZMassSum (massIntegrand)
open private translate turn diskTrial from Bolza.KYBall.KYNativeZMassSum

theorem mass_eq_columns (C : ℝ) (p : Plane) (hz : ‖KYNativeZChart.disk C p.1 p.2‖ < 1) :
    let k := diskToKlein (KYNativeZChart.disk C p.1 p.2)
    let turned : Plane := ((k.1 + k.2) / Real.sqrt 2, (k.2 - k.1) / Real.sqrt 2)
    massIntegrand C p = 32 * KYNativeZArea.density C p.1 p.2 *
      (trialZ (swapZX k) ^ 2 + trialZ (swapZX turned) ^ 2 + trialZ k ^ 2) := by
  let z := KYNativeZChart.disk C p.1 p.2
  have hFirst : diskTrial (translate z) = trialZ (swapZX (diskToKlein z)) :=
    KYNativeZMassTranslate.trialZ_readout z hz
  have hTurn := KYNativeZMassRealGeometry.turned_klein z
  have hTurnNorm : ‖turn z‖ = ‖z‖ := hTurn.1
  have hSecond : diskTrial (translate (turn z)) = trialZ (swapZX (diskToKlein (turn z))) :=
    KYNativeZMassTranslate.trialZ_readout (turn z) (hTurnNorm.trans_lt hz)
  have hTurnKlein : diskToKlein (turn z) =
      (((diskToKlein z).1 + (diskToKlein z).2) / Real.sqrt 2,
        ((diskToKlein z).2 - (diskToKlein z).1) / Real.sqrt 2) := hTurn.2
  change 96 * KYNativeZArea.density C p.1 p.2 *
      (diskTrial (translate z) ^ 2 + diskTrial (translate (turn z)) ^ 2 + diskTrial z ^ 2) / 3 = _
  rw [hFirst, hSecond, hTurnKlein]
  unfold diskTrial
  ring

private theorem translated_trial_reflect (x y : ℝ) :
    trialZ (swapZX (x, -y)) = trialZ (swapZX (x, y)) := by
  have h (a b : ℝ) : trialZ (a, -b) = trialZ (a, b) := by
    rw [trialZ_eq_polynomial, trialZ_eq_polynomial]
    simp only [Prod.fst, Prod.snd, neg_sq, show ∀ u : ℝ, (-u) ^ 4 = u ^ 4 by intro u; ring]
  simpa only [swapZX, OctagonTrialColumns.swapDenominator, Prod.fst, Prod.snd,
    mul_neg, neg_div] using
    h ((OctagonTrialColumns.upsilon - x) / (1 - OctagonTrialColumns.upsilon * x))
      (KleinOctagonSquare.chi * y / (1 - OctagonTrialColumns.upsilon * x))

/-- The mass formula uses the squared sum of the native (X,Y,Z) columns. -/
theorem mass_eq_column_sum (C : ℝ) (p : Plane) (hz : ‖KYNativeZChart.disk C p.1 p.2‖ < 1) :
    let k := diskToKlein (KYNativeZChart.disk C p.1 p.2)
    massIntegrand C p = 32 * KYNativeZArea.density C p.1 p.2 *
      ∑ j : Fin 3, column k j ^ 2 := by
  dsimp only
  let k := diskToKlein (KYNativeZChart.disk C p.1 p.2)
  have hTurn : trialZ (swapZX ((k.1 + k.2) / Real.sqrt 2, (k.2 - k.1) / Real.sqrt 2)) =
      trialZ (swapZX (swapXY k)) := by
    rw [show (k.2 - k.1) / Real.sqrt 2 = -((k.1 - k.2) / Real.sqrt 2) by ring]
    exact translated_trial_reflect _ _
  rw [mass_eq_columns C p hz]
  change 32 * KYNativeZArea.density C p.1 p.2 *
    (trialZ (swapZX k) ^ 2 +
      trialZ (swapZX ((k.1 + k.2) / Real.sqrt 2, (k.2 - k.1) / Real.sqrt 2)) ^ 2 +
      trialZ k ^ 2) = _
  rw [hTurn, Fin.sum_univ_three]
  rfl

end Bolza.KYBall.KYNativeZMassColumns

#print axioms Bolza.KYBall.KYNativeZMassColumns.mass_eq_columns
#print axioms Bolza.KYBall.KYNativeZMassColumns.mass_eq_column_sum
