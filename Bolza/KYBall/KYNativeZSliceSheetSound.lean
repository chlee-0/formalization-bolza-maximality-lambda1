/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
import Batteries.Tactic.OpenPrivate
import Bolza.KYBall.KYNativeZSliceArithmetic

/-! The comparisons needed to read the mass row from a frontier sheet. -/

set_option autoImplicit false

namespace Bolza.KYBall.KYNativeZSliceSheetSound

open KYNativeZFrontierJetCheck (Limits)
open KYNativeZSliceArithmetic (Sheet Column ColumnCaps checks merge coefficientSum products)
open private columnComparisons from Bolza.KYBall.KYNativeZSliceArithmetic

structure TrialData (table : Array (Array ℚ)) (a b : ℚ) (L : ColumnCaps) (C : Column) : Prop where
  polynomial : coefficientSum table L.radial (L.quartic ^ 2 / 4) false false ≤ C.value
  radial : (1 - (C.radialSq : ℝ)) * Real.sqrt 2 ≤ ((a / b - L.radial : ℚ) : ℝ)
  power : C.radialSq ^ 3 ≤ C.radialPower ^ 4
  trial : C.radialPower * C.value ≤ C.trial

private theorem coefficient_radial_sound {d x : ℚ}
    (h : (1 - d) * (if d ≤ 1 then 1.4142136 else 1.4142135) ≤ x) :
    (1 - (d : ℝ)) * Real.sqrt 2 ≤ (x : ℝ) := by
  have hlo : (1.4142135 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hhi : Real.sqrt 2 ≤ (1.4142136 : ℝ) := (Real.sqrt_le_iff).2 (by norm_num)
  by_cases hd : d ≤ 1
  · rw [if_pos hd] at h
    have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    have hCast : (((1 - d) * 1.4142136 : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    have hConstant : ((1.4142136 : ℚ) : ℝ) = 1.4142136 := by norm_num
    have hr : (1 - (d : ℝ)) * 1.4142136 ≤ (x : ℝ) := by
      simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, hConstant] using hCast
    exact (mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr hd')).trans hr
  · rw [if_neg hd] at h
    have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast (le_of_lt (lt_of_not_ge hd))
    have hCast : (((1 - d) * 1.4142135 : ℚ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast h
    have hConstant : ((1.4142135 : ℚ) : ℝ) = 1.4142135 := by norm_num
    have hr : (1 - (d : ℝ)) * 1.4142135 ≤ (x : ℝ) := by
      simpa only [Rat.cast_mul, Rat.cast_sub, Rat.cast_one, hConstant] using hCast
    exact (mul_le_mul_of_nonpos_left hlo (sub_nonpos.mpr hd')).trans hr

private theorem column_sound {table : Array (Array ℚ)} {a b : ℚ} {L : ColumnCaps} {C : Column}
    (h : (columnComparisons table a b L C).all id = true) : TrialData table a b L C := by
  simp only [columnComparisons, List.all_cons, List.all_nil, id_eq, Bool.and_eq_true,
    decide_eq_true_eq, and_true, and_assoc] at h
  obtain ⟨hV, _, _, hD, _, hP, _, hF, _⟩ := h
  exact ⟨hV, coefficient_radial_sound hD, hP, hF⟩

theorem trial_data {xyTable zTable : Array (Array ℚ)} {L : Limits} {S : Sheet}
    {M : Fin 9 → ℚ} (h : (checks xyTable zTable L S M).all id = true) :
    TrialData xyTable 17 20 (merge L).xy S.xy ∧ TrialData zTable 2 5 (merge L).z S.z := by
  simp only [checks, List.all_append, Bool.and_eq_true] at h
  exact ⟨column_sound h.1.1.1, column_sound h.1.1.2⟩

theorem row_budget {xyTable zTable : Array (Array ℚ)} {L : Limits} {S : Sheet}
    {M : Fin 9 → ℚ} (h : (checks xyTable zTable L S M).all id = true) (i : Fin 9) :
    products (merge L).density S i ≤ M i := by
  have hAll : (List.ofFn (fun j : Fin 9 => decide (products (merge L).density S j ≤ M j))).all id = true := by
    simp only [checks, List.all_append, Bool.and_eq_true] at h
    exact h.2
  have hMem : decide (products (merge L).density S i ≤ M i) ∈
      List.ofFn (fun j : Fin 9 => decide (products (merge L).density S j ≤ M j)) := by
    rw [List.mem_ofFn]
    exact ⟨i, rfl⟩
  exact of_decide_eq_true ((List.all_eq_true.mp hAll) _ hMem)

theorem mass_budget {xyTable zTable : Array (Array ℚ)} {L : Limits} {S : Sheet}
    {M : Fin 9 → ℚ} (h : (checks xyTable zTable L S M).all id = true) :
    (merge L).density * (2 * S.xy.trial ^ 2 + S.z.trial ^ 2) / 3 ≤ M 1 :=
  row_budget h 1

end Bolza.KYBall.KYNativeZSliceSheetSound

#print axioms Bolza.KYBall.KYNativeZSliceSheetSound.trial_data
#print axioms Bolza.KYBall.KYNativeZSliceSheetSound.row_budget
#print axioms Bolza.KYBall.KYNativeZSliceSheetSound.mass_budget
