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

namespace Bolza.CutMeshPlanarNormalCoreRadius

/-- Change the breakpoint from `a` to `b` while fixing radii at most `q`. -/
def coreRadiusMap (q a b r : ℝ) : ℝ :=
  min r q + ((b - q) / (a - q)) * max (r - q) 0

theorem coreRadiusMap_below {q a b r : ℝ} (hr : r ≤ q) : coreRadiusMap q a b r = r := by
  simp [coreRadiusMap, min_eq_left hr, max_eq_right (sub_nonpos.mpr hr)]

theorem coreRadiusMap_above {q a b r : ℝ} (hr : q ≤ r) :
    coreRadiusMap q a b r = q + ((b - q) / (a - q)) * (r - q) := by
  rw [coreRadiusMap, min_eq_right hr, max_eq_left (sub_nonneg.mpr hr)]

private theorem coreRadiusMap_above_ge {q a b r : ℝ} (ha : q < a) (hb : q < b) (hr : q ≤ r) :
    q ≤ coreRadiusMap q a b r := by
  rw [coreRadiusMap_above hr]
  exact le_add_of_nonneg_right (mul_nonneg
    (div_nonneg (sub_nonneg.mpr hb.le) (sub_nonneg.mpr ha.le)) (sub_nonneg.mpr hr))

theorem coreRadiusMap_pos {q a b r : ℝ} (hq : 0 < q) (ha : q < a) (hb : q < b) (hr : 0 < r) :
    0 < coreRadiusMap q a b r := by
  by_cases he : r ≤ q
  · rwa [coreRadiusMap_below he]
  · exact hq.trans_le (coreRadiusMap_above_ge ha hb (le_of_not_ge he))

theorem coreRadiusMap_reverse {q a b r : ℝ} (ha : q < a) (hb : q < b) :
    coreRadiusMap q b a (coreRadiusMap q a b r) = r := by
  by_cases h : r ≤ q
  · rw [coreRadiusMap_below h, coreRadiusMap_below h]
  · rw [coreRadiusMap_above (coreRadiusMap_above_ge ha hb (le_of_not_ge h)),
      coreRadiusMap_above (le_of_not_ge h)]
    field_simp [(sub_pos.mpr ha).ne', (sub_pos.mpr hb).ne'] <;> ring

theorem coreRadiusMap_le_iff {q a b r : ℝ} (ha : q < a) (hb : q < b) :
    coreRadiusMap q a b r ≤ b ↔ r ≤ a := by
  by_cases h : r ≤ q
  · rw [coreRadiusMap_below h]
    exact ⟨fun _ => h.trans ha.le, fun _ => h.trans hb.le⟩
  · have hc : 0 < (b - q) / (a - q) := div_pos (sub_pos.mpr hb) (sub_pos.mpr ha)
    have hbound : q + (b - q) / (a - q) * (a - q) = b := by
      rw [div_mul_cancel₀ _ (sub_pos.mpr ha).ne']
      ring
    rw [coreRadiusMap_above (le_of_not_ge h)]
    constructor
    · intro hle
      have H : (b - q) / (a - q) * (r - q) ≤ (b - q) / (a - q) * (a - q) := by
        linarith only [hbound, hle]
      exact (sub_le_sub_iff_right q).mp (le_of_mul_le_mul_left H hc)
    · intro hle
      have H := mul_le_mul_of_nonneg_left (sub_le_sub_right hle q) hc.le
      linarith only [hbound, H]

theorem coreRadiusMap_continuousAt {Z : Type*} [TopologicalSpace Z] {x : Z} {a b r : Z → ℝ}
    (q : ℝ) (ha : ContinuousAt a x) (hb : ContinuousAt b x) (hr : ContinuousAt r x)
    (hq : q < a x) :
    ContinuousAt (fun z => coreRadiusMap q (a z) (b z) (r z)) x :=
  (hr.inf continuousAt_const).add
    (((hb.sub continuousAt_const).div (ha.sub continuousAt_const) (sub_pos.mpr hq).ne').mul
      ((hr.sub continuousAt_const).sup continuousAt_const))

end Bolza.CutMeshPlanarNormalCoreRadius
