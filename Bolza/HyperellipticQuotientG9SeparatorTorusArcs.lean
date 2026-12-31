/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorTorusArcs

open Set Function
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval

/-- The first semicircle in the product model. -/
def near (t : unitInterval) : UnitAddCircle := circlePoint (t.val / 2)

/-- The complementary semicircle, with matching end labels. -/
def far (t : unitInterval) : UnitAddCircle := circlePoint (1 - t.val / 2)

theorem near_continuous : Continuous near :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtypeVal.div_const 2)

theorem far_continuous : Continuous far :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_const.sub (continuous_subtypeVal.div_const 2))

private theorem near_mem (t : unitInterval) : t.val / 2 ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨by linarith [t.property.1], by linarith [t.property.2]⟩

private theorem far_mem (t : unitInterval) : 1 - t.val / 2 ∈ Icc (1 / 2 : ℝ) (0 + 1) :=
  ⟨by linarith [t.property.2], by linarith [t.property.1]⟩

theorem near_injective : Injective near := by
  intro s t h
  have he := circle_interval_inj_left (s := (0 : ℝ)) (t := 1 / 2)
    (by norm_num) (near_mem s) (near_mem t) h
  apply Subtype.ext
  linarith only [he]

theorem far_injective : Injective far := by
  intro s t h
  have he := circle_interval_inj_right (s := (0 : ℝ)) (t := 1 / 2)
    (by norm_num) (far_mem s) (far_mem t) h
  apply Subtype.ext
  linarith only [he]

theorem near_range : range near = circlePoint '' Icc (0 : ℝ) (1 / 2) := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨t.val / 2, near_mem t, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    let u : unitInterval := ⟨2 * t, by constructor <;> linarith [ht.1, ht.2]⟩
    refine ⟨u, congrArg circlePoint ?_⟩
    change 2 * t / 2 = t
    linarith

theorem far_range : range far = circlePoint '' Icc (1 / 2 : ℝ) (0 + 1) := by
  apply Subset.antisymm
  · rintro _ ⟨t, rfl⟩
    exact ⟨1 - t.val / 2, far_mem t, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    let u : unitInterval := ⟨2 * (1 - t), by constructor <;> linarith [ht.1, ht.2]⟩
    refine ⟨u, congrArg circlePoint ?_⟩
    change 1 - (2 * (1 - t)) / 2 = t
    linarith

theorem arcs_cover : range near ∪ range far = univ := by
  rw [near_range, far_range, circle_interval_cover]

private theorem far_zero : far 0 = near 0 := by
  change circlePoint (1 - 0 / 2) = circlePoint (0 / 2)
  simpa only [zero_div, sub_zero, zero_add] using circlePoint_period 0

private theorem far_one : far 1 = near 1 := by
  change circlePoint (1 - 1 / 2) = circlePoint (1 / 2)
  exact congrArg circlePoint (by norm_num)

/-- The two semicircles match exactly at their two labelled ends. -/
theorem far_eq_near (s t : unitInterval) :
    far s = near t ↔ s = t ∧ (s = 0 ∨ s = 1) := by
  constructor
  · intro h
    have hm : far s ∈ range near ∩ range far := ⟨⟨t, h.symm⟩, mem_range_self s⟩
    rw [near_range, far_range, circle_intervals_meet (s := (0 : ℝ)) (t := 1 / 2) (by norm_num) (by norm_num)] at hm
    have hends : far s = near 0 ∨ far s = near 1 := by
      simpa only [mem_insert_iff, mem_singleton_iff, near,
        show (↑(0 : unitInterval) : ℝ) = 0 from rfl,
        show (↑(1 : unitInterval) : ℝ) = 1 from rfl, zero_div] using hm
    rcases hends with hz | hz
    · have hs : s = 0 := far_injective (hz.trans far_zero.symm)
      have ht : t = 0 := near_injective (h.symm.trans hz)
      exact ⟨hs.trans ht.symm, Or.inl hs⟩
    · have hs : s = 1 := far_injective (hz.trans far_one.symm)
      have ht : t = 1 := near_injective (h.symm.trans hz)
      exact ⟨hs.trans ht.symm, Or.inr hs⟩
  · rintro ⟨rfl, rfl | rfl⟩
    · exact far_zero
    · exact far_one

end Bolza.HyperellipticQuotientG9SeparatorTorusArcs
