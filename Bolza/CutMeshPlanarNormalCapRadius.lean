/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Order.Lattice
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCapRadius

/-- Send the radius `a` to `b` by two linear pieces, with the unit
radius and all larger radii fixed. This formula is continuous at the joins. -/
def radiusMap (a b r : ℝ) : ℝ :=
  (b / a) * min r a + ((1 - b) / (1 - a)) * (min r 1 - min r a) + max (r - 1) 0

theorem radiusMap_inner {a b r : ℝ} (ha : a ≤ 1) (hr : r ≤ a) :
    radiusMap a b r = (b / a) * r := by
  have hr₁ := hr.trans ha
  simp [radiusMap, min_eq_left hr, min_eq_left hr₁, max_eq_right (sub_nonpos.mpr hr₁)]

theorem radiusMap_middle {a b r : ℝ} (ha : a ≠ 0) (har : a ≤ r) (hr : r ≤ 1) :
    radiusMap a b r = b + ((1 - b) / (1 - a)) * (r - a) := by
  rw [radiusMap, min_eq_right har, min_eq_left hr, max_eq_right (sub_nonpos.mpr hr),
    div_mul_cancel₀ b ha, add_zero]

theorem radiusMap_outer {a b r : ℝ} (ha₀ : a ≠ 0) (ha₁ : a < 1) (hr : 1 ≤ r) :
    radiusMap a b r = r := by
  have hden : 1 - a ≠ 0 := (sub_pos.mpr ha₁).ne'
  rw [radiusMap, min_eq_right (ha₁.le.trans hr), min_eq_right hr, max_eq_left (sub_nonneg.mpr hr),
    div_mul_cancel₀ _ ha₀, div_mul_cancel₀ _ hden]
  ring

private theorem radiusMap_inner_le {a b r : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hr : r ≤ a) : radiusMap a b r ≤ b := by
  rw [radiusMap_inner ha₁.le hr]
  calc
    b / a * r ≤ b / a * a := mul_le_mul_of_nonneg_left hr (div_nonneg hb₀.le ha₀.le)
    _ = b := div_mul_cancel₀ _ ha₀.ne'

private theorem radiusMap_middle_bounds {a b r : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₁ : b < 1) (har : a ≤ r) (hr : r ≤ 1) :
    b ≤ radiusMap a b r ∧ radiusMap a b r ≤ 1 := by
  have hc : 0 < (1 - b) / (1 - a) := div_pos (sub_pos.mpr hb₁) (sub_pos.mpr ha₁)
  rw [radiusMap_middle ha₀.ne' har hr]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hc.le (sub_nonneg.mpr har)), ?_⟩
  calc
    b + (1 - b) / (1 - a) * (r - a) ≤ b + (1 - b) / (1 - a) * (1 - a) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_right hr a) hc.le)
    _ = 1 := by rw [div_mul_cancel₀ _ (sub_pos.mpr ha₁).ne']; ring

theorem radiusMap_pos {a b r : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (hr : 0 < r) : 0 < radiusMap a b r := by
  by_cases h : r ≤ a
  · rw [radiusMap_inner ha₁.le h]
    exact mul_pos (div_pos hb₀ ha₀) hr
  · by_cases h' : r ≤ 1
    · exact hb₀.trans_le (radiusMap_middle_bounds ha₀ ha₁ hb₁ (le_of_not_ge h) h').1
    · rwa [radiusMap_outer ha₀.ne' ha₁ (le_of_not_ge h')]

theorem radiusMap_le_iff {a b r : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) : radiusMap a b r ≤ b ↔ r ≤ a := by
  refine ⟨?_, radiusMap_inner_le ha₀ ha₁ hb₀⟩
  intro hz
  by_contra hn
  have h := lt_of_not_ge hn
  by_cases hr : r ≤ 1
  · rw [radiusMap_middle ha₀.ne' h.le hr] at hz
    exact (not_le_of_gt (lt_add_of_pos_right b
      (mul_pos (div_pos (sub_pos.mpr hb₁) (sub_pos.mpr ha₁)) (sub_pos.mpr h)))) hz
  · rw [radiusMap_outer ha₀.ne' ha₁ (le_of_not_ge hr)] at hz
    exact hr (hz.trans hb₁.le)

theorem radiusMap_reverse {a b r : ℝ} (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) : radiusMap b a (radiusMap a b r) = r := by
  by_cases h : r ≤ a
  · rw [radiusMap_inner hb₁.le (radiusMap_inner_le ha₀ ha₁ hb₀ h), radiusMap_inner ha₁.le h]
    field_simp [ha₀.ne', hb₀.ne'] <;> ring
  · by_cases hr : r ≤ 1
    · obtain ⟨hl, hu⟩ := radiusMap_middle_bounds ha₀ ha₁ hb₁ (le_of_not_ge h) hr
      rw [radiusMap_middle hb₀.ne' hl hu, radiusMap_middle ha₀.ne' (le_of_not_ge h) hr]
      field_simp [(sub_pos.mpr ha₁).ne', (sub_pos.mpr hb₁).ne'] <;> ring
    · rw [radiusMap_outer ha₀.ne' ha₁ (le_of_not_ge hr), radiusMap_outer hb₀.ne' hb₁ (le_of_not_ge hr)]

theorem radiusMap_continuousAt {Z : Type*} [TopologicalSpace Z] {x : Z} {a b r : Z → ℝ}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hr : ContinuousAt r x)
    (h₀ : a x ≠ 0) (h₁ : a x < 1) :
    ContinuousAt (fun y => radiusMap (a y) (b y) (r y)) x :=
  (((hb.div ha h₀).mul (hr.inf ha)).add
    (((continuousAt_const.sub hb).div (continuousAt_const.sub ha) (sub_pos.mpr h₁).ne').mul
      ((hr.inf continuousAt_const).sub (hr.inf ha)))).add
    ((hr.sub continuousAt_const).sup continuousAt_const)

end Bolza.CutMeshPlanarNormalCapRadius
