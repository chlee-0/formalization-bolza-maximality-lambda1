/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutModelBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaHoleRamps

open Set Metric
open ThinPartFermi (Plane)
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary

/-- A turn across a vertical strip above an inner hole. The strip is
narrower than the hole, so it has no points on the middle horizontal
line of the compact model. -/
def holeRamp (i : Fin 4) (x : ℝ) : ℝ :=
  min 1 (max 0 (2 * (x - (modelCenter i).1 + 1 / 4)))

theorem continuous_holeRamp (i : Fin 4) : Continuous (holeRamp i) :=
  continuous_const.min (continuous_const.max
    (continuous_const.mul ((continuous_id.sub continuous_const).add continuous_const)))

theorem holeRamp_left (i : Fin 4) {x : ℝ} (h : x ≤ (modelCenter i).1 - 1 / 4) :
    holeRamp i x = 0 := by
  rw [holeRamp, max_eq_left (by linarith only [h]), min_eq_right zero_le_one]

theorem holeRamp_right (i : Fin 4) {x : ℝ} (h : (modelCenter i).1 + 1 / 4 ≤ x) :
    holeRamp i x = 1 := by
  rw [holeRamp, min_eq_left]
  exact (show (1 : ℝ) ≤ 2 * (x - (modelCenter i).1 + 1 / 4) by
    linarith only [h]).trans (le_max_right _ _)

private theorem modelCenter_height (i : Fin 4) : (modelCenter i).2 = 0 := by
  fin_cases i <;> rfl

private theorem away_from_inner_center (i : Fin 4) (hi : i ≠ 0) (p : fourHoledRegion) :
    (1 / 2 : ℝ) ≤ ‖p.val - modelCenter i‖ := by
  fin_cases i
  · exact (hi rfl).elim
  · exact p.property.2.1
  · change (1 / 2 : ℝ) ≤ ‖p.val - (0 : Plane)‖
    rw [sub_zero]
    exact p.property.2.2.1
  · exact p.property.2.2.2

/-- Along the horizontal diameter of the model, an inner hole's
ramp has already reached one of its two integer values. -/
theorem holeRamp_middle (i : Fin 4) (hi : i ≠ 0) (p : fourHoledRegion) (h : p.val.2 = 0) :
    holeRamp i p.val.1 = 0 ∨ holeRamp i p.val.1 = 1 := by
  have hd := away_from_inner_center i hi p
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, modelCenter_height, h, sub_zero, norm_zero,
    max_eq_left (norm_nonneg _), Real.norm_eq_abs] at hd
  by_cases hside : p.val.1 ≤ (modelCenter i).1
  · rw [abs_of_nonpos (sub_nonpos.mpr hside)] at hd
    exact Or.inl (holeRamp_left i (by linarith only [hd]))
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hside))] at hd
    exact Or.inr (holeRamp_right i (by linarith only [hd]))

/-- Two distinct inner holes have separated horizontal projections. -/
theorem inner_centers_separated {i k : Fin 4} (hi : i ≠ 0) (hk : k ≠ 0) (hik : i ≠ k) :
    (modelCenter k).1 + 2 ≤ (modelCenter i).1 ∨
      (modelCenter i).1 + 2 ≤ (modelCenter k).1 := by
  fin_cases i <;> fin_cases k <;>
    first
    | exact (hi rfl).elim
    | exact (hk rfl).elim
    | exact (hik rfl).elim
    | norm_num [modelCenter]

theorem holeRamp_other_inner_bank {i k : Fin 4} (hi : i ≠ 0) (hk : k ≠ 0) (hik : i ≠ k)
    {p : fourHoledRegion} (hp : p ∈ modelBank k) :
    holeRamp i p.val.1 = 0 ∨ holeRamp i p.val.1 = 1 := by
  have hm : dist p.val (modelCenter k) = modelRadius k := mem_sphere.mp hp
  have hr : modelRadius k = (1 / 2 : ℝ) := by
    fin_cases k
    · exact (hk rfl).elim
    all_goals norm_num [modelRadius]
  rw [hr, dist_eq_norm, Prod.norm_def, Prod.fst_sub, Real.norm_eq_abs] at hm
  have hx : |p.val.1 - (modelCenter k).1| ≤ (1 / 2 : ℝ) :=
    (le_max_left _ _).trans hm.le
  rcases inner_centers_separated hi hk hik with hl | hh
  · exact Or.inl (holeRamp_left i (by linarith only [hl, (abs_le.mp hx).2]))
  · exact Or.inr (holeRamp_right i (by linarith only [hh, (abs_le.mp hx).1]))

theorem inner_center_bounds (k : Fin 4) :
    -2 ≤ (modelCenter k).1 ∧ (modelCenter k).1 ≤ 2 := by
  fin_cases k <;> norm_num [modelCenter]

theorem inner_bank_height {k : Fin 4} (hk : k ≠ 0)
    {p : fourHoledRegion} (hp : p ∈ modelBank k) : p.val.2 ≤ 1 / 2 := by
  have hm : dist p.val (modelCenter k) = modelRadius k := mem_sphere.mp hp
  have hr : modelRadius k = (1 / 2 : ℝ) := by
    fin_cases k
    · exact (hk rfl).elim
    all_goals norm_num [modelRadius]
  rw [hr, dist_eq_norm, Prod.norm_def, Prod.snd_sub, modelCenter_height, sub_zero,
    Real.norm_eq_abs] at hm
  exact (le_abs_self _).trans ((le_max_right _ _).trans hm.le)

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaHoleRamps
