/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyRadialPush

open Set

/-- A continuous radial displacement supported on the positive interval up to `3/2`. -/
def bump (r : ℝ) : ℝ := max 0 (min r (3 / 2 - r))

def push (r : ℝ) : ℝ := r + (bump r - bump (-r)) / 2

private theorem bump_continuous : Continuous bump :=
  continuous_const.max (continuous_id.min (continuous_const.sub continuous_id))

theorem push_continuous : Continuous push :=
  continuous_id.add ((bump_continuous.sub (bump_continuous.comp continuous_neg)).div_const 2)

private theorem bump_nonpos_arg {r : ℝ} (hr : r ≤ 0) : bump r = 0 :=
  max_eq_left ((min_le_left _ _).trans hr)

private theorem push_nonneg_arg {r : ℝ} (hr : 0 ≤ r) : push r = r + bump r / 2 := by
  rw [push, bump_nonpos_arg (neg_nonpos.mpr hr), sub_zero]

private theorem push_neg (r : ℝ) : push (-r) = -push r := by
  simp only [push, neg_neg]
  ring

private theorem push_bounds_pos {r : ℝ} (hr : 0 ≤ r) (h2 : r < 2) :
    r ≤ push r ∧ push r < 2 := by
  rw [push_nonneg_arg hr]
  have hb : 0 ≤ bump r := le_max_left _ _
  have ht : bump r < 2 * (2 - r) := by
    unfold bump
    exact max_lt (by linarith only [h2])
      ((min_le_right _ _).trans_lt (by linarith only [h2]))
  exact ⟨by linarith only [hb], by linarith only [ht]⟩

private theorem push_interior_pos {r : ℝ} (hr : 1 ≤ r) : 1 < push r := by
  rw [push_nonneg_arg (by linarith only [hr])]
  by_cases h : 1 < r
  · have hb : 0 ≤ bump r := le_max_left _ _
    linarith only [h, hb]
  · have he : r = 1 := le_antisymm (le_of_not_gt h) hr
    subst r
    norm_num [bump, max_def, min_def]

theorem push_interior {r : ℝ} (hr : 1 ≤ |r|) : 1 < |push r| := by
  by_cases h : 0 ≤ r
  · rw [abs_of_nonneg h] at hr
    exact (push_interior_pos hr).trans_le (le_abs_self _)
  · rw [abs_of_neg (lt_of_not_ge h)] at hr
    have hp := push_interior_pos hr
    rw [push_neg] at hp
    exact hp.trans_le (neg_le_abs _)

theorem push_fixed {r : ℝ} (hr : 3 / 2 ≤ |r|) : push r = r := by
  have hpos : ∀ s : ℝ, 3 / 2 ≤ s → push s = s := by
    intro s hs
    rw [push_nonneg_arg (by linarith only [hs])]
    have hb : bump s = 0 := max_eq_left ((min_le_right _ _).trans (by linarith only [hs]))
    rw [hb, zero_div, add_zero]
  by_cases h : 0 ≤ r
  · rw [abs_of_nonneg h] at hr
    exact hpos r hr
  · rw [abs_of_neg (lt_of_not_ge h)] at hr
    have hp := hpos (-r) hr
    rw [push_neg] at hp
    linarith only [hp]

def pushInterval (r : ℝ) : Set ℝ := Icc (min r (push r)) (max r (push r))

theorem mem_pushInterval_start (r : ℝ) : r ∈ pushInterval r :=
  ⟨min_le_left _ _, le_max_left _ _⟩

theorem mem_pushInterval_end (r : ℝ) : push r ∈ pushInterval r :=
  ⟨min_le_right _ _, le_max_right _ _⟩

/-- Along the segment to the pushed point the absolute radius cannot decrease. -/
theorem pushInterval_bounds {r s : ℝ} (hr : |r| < 2) (hs : s ∈ pushInterval r) :
    |r| ≤ |s| ∧ |s| < 2 := by
  change min r (push r) ≤ s ∧ s ≤ max r (push r) at hs
  by_cases h : 0 ≤ r
  · rw [abs_of_nonneg h] at hr ⊢
    obtain ⟨hp, h2⟩ := push_bounds_pos h hr
    rw [min_eq_left hp, max_eq_right hp] at hs
    rw [abs_of_nonneg (h.trans hs.1)]
    exact ⟨hs.1, hs.2.trans_lt h2⟩
  · have hn := lt_of_not_ge h
    rw [abs_of_neg hn] at hr ⊢
    obtain ⟨hp, h2⟩ := push_bounds_pos (neg_nonneg.mpr hn.le) hr
    rw [push_neg] at hp h2
    have he : push r ≤ r := by linarith only [hp]
    rw [min_eq_right he, max_eq_left he] at hs
    rw [abs_of_neg (hs.2.trans_lt hn)]
    exact ⟨by linarith only [hs.2], by linarith only [hs.1, h2]⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyRadialPush
