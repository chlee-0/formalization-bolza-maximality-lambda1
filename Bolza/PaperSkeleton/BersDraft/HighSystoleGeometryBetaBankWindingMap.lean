/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaHoleRamps
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaBankWindingMap

open Set Metric
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary
open HighSystoleGeometryBetaHoleRamps

/-- Turn around the first bank, and cancel the outer period by a turn
around the second bank when it is also an inner hole. -/
def bankDifference (i j : Fin 4) (x : ℝ) : ℝ :=
  holeRamp i x - if j = 0 then 0 else holeRamp j x

private def upperCutoff (j : Fin 4) (y : ℝ) : ℝ :=
  if j = 0 then 1 else min 1 (max 0 (4 - y))

private theorem upperCutoff_one (j : Fin 4) {y : ℝ} (hy : y ≤ 3) :
    upperCutoff j y = 1 := by
  by_cases hj : j = 0
  · simp [upperCutoff, hj]
  · rw [upperCutoff, if_neg hj, min_eq_left]
    exact (show (1 : ℝ) ≤ 4 - y by linarith only [hy]).trans (le_max_right _ _)

private theorem continuous_upper (i j : Fin 4) :
    Continuous (fun p : fourHoledRegion => upperCutoff j p.val.2 * bankDifference i j p.val.1) := by
  have hc : Continuous (upperCutoff j) := by
    change Continuous (fun y : ℝ => if j = 0 then 1 else min 1 (max 0 (4 - y)))
    by_cases hj : j = 0
    · simpa only [if_pos hj] using
        (continuous_const : Continuous (fun _ : ℝ => (1 : ℝ)))
    · simpa only [if_neg hj] using
        (continuous_const.min (continuous_const.max (continuous_const.sub continuous_id)) :
          Continuous (fun y : ℝ => min 1 (max 0 (4 - y))))
  have hd : Continuous (bankDifference i j) := by
    unfold bankDifference
    apply (continuous_holeRamp i).sub
    by_cases hj : j = 0
    · simpa only [if_pos hj] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
    · simpa only [if_neg hj] using continuous_holeRamp j
  exact (hc.comp (continuous_snd.comp continuous_subtypeVal)).mul
    (hd.comp (continuous_fst.comp continuous_subtypeVal))

private theorem circle_one_zero : ((1 : ℝ) : UnitAddCircle) = 0 :=
  AddCircle.coe_period (1 : ℝ)

private theorem ramp_bits_zero {a b : ℝ}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ((a - b : ℝ) : UnitAddCircle) = 0 := by
  rw [AddCircle.coe_sub, sub_eq_zero]
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [AddCircle.coe_zero, circle_one_zero]

private theorem middle_zero (i j : Fin 4) (hi : i ≠ 0) (p : fourHoledRegion)
    (hy : p.val.2 = 0) : ((upperCutoff j p.val.2 * bankDifference i j p.val.1 : ℝ) : UnitAddCircle) = 0 := by
  have hy' : p.val.2 ≤ 3 := by linarith only [hy]
  rw [upperCutoff_one j hy', one_mul, bankDifference]
  apply ramp_bits_zero (holeRamp_middle i hi p hy)
  by_cases hj : j = 0
  · simp only [if_pos hj, true_or]
  · rw [if_neg hj]
    exact holeRamp_middle j hj p hy

/-- The circle-valued test is zero below the central diameter. Its real
formula on the upper half agrees there because both ramps are integral. -/
@[no_expose] def bankWindingMap (i j : Fin 4) (hi : i ≠ 0) : C(fourHoledRegion, UnitAddCircle) :=
  ⟨fun p => if 0 ≤ p.val.2 then
      ((upperCutoff j p.val.2 * bankDifference i j p.val.1 : ℝ) : UnitAddCircle) else 0,
    ((AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_upper i j)).if_le
      continuous_const continuous_const (continuous_snd.comp continuous_subtypeVal)
      (fun p h => middle_zero i j hi p h.symm)⟩

theorem windingMap_zero_below (i j : Fin 4) (hi : i ≠ 0) {p : fourHoledRegion}
    (hp : p.val.2 ≤ 0) : bankWindingMap i j hi p = 0 := by
  change (if 0 ≤ p.val.2 then
      ((upperCutoff j p.val.2 * bankDifference i j p.val.1 : ℝ) : UnitAddCircle) else 0) = 0
  by_cases ht : 0 ≤ p.val.2
  · rw [if_pos ht]
    exact middle_zero i j hi p (le_antisymm hp ht)
  · rw [if_neg ht]

theorem windingMap_upper_in_box (i j : Fin 4) (hi : i ≠ 0) {p : fourHoledRegion}
    (h₀ : 0 ≤ p.val.2) (h₁ : p.val.2 ≤ 3) :
    bankWindingMap i j hi p = (bankDifference i j p.val.1 : UnitAddCircle) := by
  change (if 0 ≤ p.val.2 then
    ((upperCutoff j p.val.2 * bankDifference i j p.val.1 : ℝ) : UnitAddCircle) else 0) = _
  rw [if_pos h₀, upperCutoff_one j h₁, one_mul]

private theorem value_zero_on_outer (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0)
    {p : fourHoledRegion} (hp : p ∈ modelBank 0) :
    bankWindingMap i j hi p = 0 := by
  by_cases h₀ : 0 ≤ p.val.2
  · have hm : dist p.val (0 : Plane) = 4 := mem_sphere.mp hp
    rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg h₀] at hm
    change (if 0 ≤ p.val.2 then
      ((upperCutoff j p.val.2 * bankDifference i j p.val.1 : ℝ) : UnitAddCircle) else 0) = 0
    rw [if_pos h₀]
    by_cases ht : p.val.2 = 4
    · simp only [upperCutoff, if_neg hj, ht, sub_self, max_self,
        min_eq_right zero_le_one, zero_mul, AddCircle.coe_zero]
    · have hmax : |p.val.1| = 4 := by
        by_cases hxy : p.val.2 ≤ |p.val.1|
        · rwa [max_eq_left hxy] at hm
        · rw [max_eq_right (le_of_not_ge hxy)] at hm
          exact (ht hm).elim
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 4) |>.mp hmax with h | h
      · rw [bankDifference, if_neg hj,
          holeRamp_right i (x := p.val.1) (by linarith only [h, (inner_center_bounds i).2]),
          holeRamp_right j (x := p.val.1) (by linarith only [h, (inner_center_bounds j).2]),
          sub_self, mul_zero, AddCircle.coe_zero]
      · rw [bankDifference, if_neg hj,
          holeRamp_left i (x := p.val.1) (by linarith only [h, (inner_center_bounds i).1]),
          holeRamp_left j (x := p.val.1) (by linarith only [h, (inner_center_bounds j).1]),
          sub_self, mul_zero, AddCircle.coe_zero]
  · exact windingMap_zero_below i j hi (le_of_not_ge h₀)

/-- The map is constant on the two banks of the cuff retained in the
once-cut surface. Consequently it can pass through their gluing. -/
theorem windingMap_zero_other_bank (i j : Fin 4) (hi : i ≠ 0) {k : Fin 4}
    (hki : k ≠ i) (hkj : k ≠ j) {p : fourHoledRegion} (hp : p ∈ modelBank k) :
    bankWindingMap i j hi p = 0 := by
  by_cases hk : k = 0
  · subst k
    exact value_zero_on_outer i j hi hkj.symm hp
  · by_cases h₀ : 0 ≤ p.val.2
    · rw [windingMap_upper_in_box i j hi h₀
        ((inner_bank_height hk hp).trans (by norm_num)), bankDifference]
      apply ramp_bits_zero (holeRamp_other_inner_bank hi hk hki.symm hp)
      by_cases hj : j = 0
      · simp only [if_pos hj, true_or]
      · rw [if_neg hj]
        exact holeRamp_other_inner_bank hj hk hkj.symm hp
    · exact windingMap_zero_below i j hi (le_of_not_ge h₀)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaBankWindingMap
