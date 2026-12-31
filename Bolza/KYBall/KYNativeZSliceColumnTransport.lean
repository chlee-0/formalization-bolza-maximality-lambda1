/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZFrontierCellColumns
import Bolza.KYBall.KYNativeZMassAnalytic
import Bolza.KYBall.KYNativeZSliceTrialReadout

/-! Read the frontier column coordinates in the complex mass trial's formulas. -/

noncomputable section
set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSliceColumnTransport

open KYNativeZEllipseDisk (diskC)
open KYNativeZFrontierJetCheck (Limits ColumnLimits AxisLimits)
open KYNativeZFrontierCellColumns (CellColumns translated)
open KYNativeZMassComplexTrial (radial klein)
open KYNativeZMassComplex (turnPartner)
open KYNativeZMassAxisFormula (denominator radial_translated klein_translated)
open KYNativeZMassAnalytic (shift)
open KYNativeZSliceArithmetic (ColumnCaps merge)
open KYNativeZSliceTrialReadout (ColumnInput)
open private v from Bolza.KYBall.KYNativeZFrontierCellColumns
open private axisParameter factor_denominator turn_product from Bolza.KYBall.KYNativeZMassAnalytic
open private translate turn from Bolza.KYBall.KYNativeZMassSum

private theorem sqrt_two_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem sqrt_two_times_chi :
    (Real.sqrt 2 : ℂ) * ((Real.sqrt 2 - 1 : ℝ) : ℂ) = 1 - v ^ 2 := by
  have hChi : 0 ≤ Real.sqrt 2 - 1 :=
    sub_nonneg.mpr (Real.le_sqrt_of_sq_le (by norm_num))
  have hSquare : v ^ 2 = ((Real.sqrt 2 - 1 : ℝ) : ℂ) := by
    rw [v, ← Complex.ofReal_pow, Real.sq_sqrt hChi]
  rw [hSquare, Complex.ofReal_sub, Complex.ofReal_one]
  calc
    _ = (Real.sqrt 2 : ℂ) ^ 2 - (Real.sqrt 2 : ℂ) := by ring
    _ = _ := by rw [sqrt_two_sq]; ring

private theorem translated_input {L : AxisLimits} {z w : ℂ} {C : ColumnCaps}
    (hR : (L.col.radial : ℝ) ≤ (C.radial : ℝ))
    (hQ : (L.col.quartic : ℝ) ≤ (C.quartic : ℝ))
    (h : translated L z w (z * w)) :
    ColumnInput C (17 / 20) (translate z) (translate w) := by
  let D := 1 + z * w - shift z w
  obtain ⟨hCol, _, hD, hz, hw⟩ := h
  change D ≠ 0 at hD
  have hS : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hFactor : denominator v z w = (Real.sqrt 2 : ℂ) * D :=
    factor_denominator z w
  have hDen : denominator v z w ≠ 0 := by
    rw [hFactor]
    exact mul_ne_zero hS hD
  have hRad : radial (translate z) (translate w) =
      ((Real.sqrt 2 - 1 : ℝ) : ℂ) * ((1 - z * w) / D) := by
    change radial (KYNativeZMassAxisFormula.translate v z) (KYNativeZMassAxisFormula.translate v w) = _
    rw [radial_translated hz hw hDen, hFactor, ← sqrt_two_times_chi]
    field_simp [hS, hD] <;> ring
  have hFirst : klein (translate z) (translate w) =
      (z - v) * (1 - v * w) * ((Real.sqrt 2 : ℂ) / D) := by
    change klein (KYNativeZMassAxisFormula.translate v z) (KYNativeZMassAxisFormula.translate v w) = _
    rw [klein_translated hz hw hDen, hFactor, ← sqrt_two_sq]
    field_simp [hS, hD] <;> ring
  have hPartner : klein (translate w) (translate z) =
      (w - v) * (1 - v * z) * ((Real.sqrt 2 : ℂ) / D) := by
    have hSwap : denominator v w z = denominator v z w := by
      simp only [denominator, mul_comm w z, add_comm w z]
    have hDen' : denominator v w z ≠ 0 := hSwap.symm ▸ hDen
    change klein (KYNativeZMassAxisFormula.translate v w) (KYNativeZMassAxisFormula.translate v z) = _
    rw [klein_translated hw hz hDen', hSwap, hFactor, ← sqrt_two_sq]
    field_simp [hS, hD] <;> ring
  constructor
  · rw [hRad]
    simpa only [D, shift, show axisParameter = v from rfl, Complex.ofReal_div,
      Complex.ofReal_ofNat, Rat.cast_div, Rat.cast_ofNat] using hCol.radial.trans hR
  · rw [hFirst, hPartner]
    exact hCol.quartic.trans hQ

set_option maxHeartbeats 800000 in
theorem column_inputs {L : Limits} {z w : ℂ} (h : CellColumns L z w) :
    ColumnInput (merge L).xy (17 / 20) (translate z) (translate w) ∧
    ColumnInput (merge L).xy (17 / 20) (translate (turn z)) (translate (turnPartner w)) ∧
    ColumnInput (merge L).z (2 / 5) z w := by
  have hX : (L.xAxis.col.radial : ℝ) ≤ ((merge L).xy.radial : ℝ) := by
    exact_mod_cast (le_max_left L.xAxis.col.radial L.yAxis.col.radial)
  have hXQ : (L.xAxis.col.quartic : ℝ) ≤ ((merge L).xy.quartic : ℝ) := by
    exact_mod_cast (le_max_left L.xAxis.col.quartic L.yAxis.col.quartic)
  have hY : (L.yAxis.col.radial : ℝ) ≤ ((merge L).xy.radial : ℝ) := by
    exact_mod_cast (le_max_right L.xAxis.col.radial L.yAxis.col.radial)
  have hYQ : (L.yAxis.col.quartic : ℝ) ≤ ((merge L).xy.quartic : ℝ) := by
    exact_mod_cast (le_max_right L.xAxis.col.quartic L.yAxis.col.quartic)
  have hTurn : translated L.yAxis (turn z) (turnPartner w) (z * w) := h.yAxis
  rw [← turn_product z w] at hTurn
  refine ⟨translated_input hX hXQ h.xAxis, translated_input hY hYQ hTurn, ?_⟩
  refine ⟨?_, ?_⟩
  · simpa only [merge, radial, Complex.ofReal_div, Complex.ofReal_ofNat,
      Rat.cast_div, Rat.cast_ofNat] using h.zAxis.radial
  · simpa only [merge, klein, mul_comm w z] using h.zAxis.quartic

end Bolza.KYBall.KYNativeZSliceColumnTransport

#print axioms Bolza.KYBall.KYNativeZSliceColumnTransport.column_inputs
