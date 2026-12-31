/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.HyperellipticQuotientG9SeparatorCutPantsHalf
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.HyperellipticQuotientG9SeparatorCutPantsDouble

open Set Function
open Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open HyperellipticQuotientG9SeparatorCutPantsHalf
open HyperellipticQuotientG9SeparatorCutSquareTorus

private theorem half_angle_inj (b : Bool) {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (h : circlePoint (angleReal b y) = circlePoint (angleReal b z)) : y = z := by
  cases b
  · have h' := circle_interval_inj_left (by norm_num : (3 / 4 : ℝ) < 1 / 4 + 1)
      (angleReal_false_mem hy) (angleReal_false_mem hz) h
    change 3 / 4 - y / 2 = 3 / 4 - z / 2 at h'
    linarith
  · have h' := circle_interval_inj_right (by norm_num : (1 / 4 : ℝ) < 3 / 4)
      (angleReal_true_mem hy) (angleReal_true_mem hz) h
    change 3 / 4 + y / 2 = 3 / 4 + z / 2 at h'
    linarith

private theorem angle_zero : circlePoint (angleReal false 0) =
    circlePoint (angleReal true 0) := by
  apply congrArg circlePoint
  change (3 / 4 : ℝ) - 0 / 2 = 3 / 4 + 0 / 2
  norm_num

private theorem angle_one : circlePoint (angleReal false 1) =
    circlePoint (angleReal true 1) := by
  change circlePoint ((3 / 4 : ℝ) - 1 / 2) = circlePoint (3 / 4 + 1 / 2)
  rw [show (3 / 4 : ℝ) - 1 / 2 = 1 / 4 by norm_num,
    show (3 / 4 : ℝ) + 1 / 2 = 1 / 4 + 1 by norm_num, circlePoint_period]

private theorem half_angle_overlap {y z : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (h : circlePoint (angleReal false y) = circlePoint (angleReal true z)) :
    y = z ∧ (y = 0 ∨ y = 1) := by
  have hm : circlePoint (angleReal false y) ∈
      circlePoint '' Icc (1 / 4 : ℝ) (3 / 4) ∩ circlePoint '' Icc (3 / 4 : ℝ) (1 / 4 + 1) :=
    ⟨⟨_, angleReal_false_mem hy, rfl⟩, ⟨_, angleReal_true_mem hz, h.symm⟩⟩
  rw [circle_intervals_meet (by norm_num : (1 / 4 : ℝ) < 3 / 4)
    (by norm_num : (3 / 4 : ℝ) < 1 / 4 + 1)] at hm
  have hc : circlePoint (angleReal false y) = circlePoint (1 / 4) ∨
      circlePoint (angleReal false y) = circlePoint (3 / 4) := by
    simpa only [mem_insert_iff, mem_singleton_iff] using hm
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  rcases hc with hleft | hright
  · have hb : circlePoint (angleReal false 1) = circlePoint (1 / 4) := by
      apply congrArg circlePoint
      change (3 / 4 : ℝ) - 1 / 2 = 1 / 4
      norm_num
    have hyl := half_angle_inj false hy h1 (hleft.trans hb.symm)
    have hzl := half_angle_inj true hz h1 (h.symm.trans ((hleft.trans hb.symm).trans angle_one))
    exact ⟨hyl.trans hzl.symm, Or.inr hyl⟩
  · have hb : circlePoint (angleReal false 0) = circlePoint (3 / 4) := by
      apply congrArg circlePoint
      change (3 / 4 : ℝ) - 0 / 2 = 3 / 4
      norm_num
    have hyr := half_angle_inj false hy h0 (hright.trans hb.symm)
    have hzr := half_angle_inj true hz h0 (h.symm.trans ((hright.trans hb.symm).trans angle_zero))
    exact ⟨hyr.trans hzr.symm, Or.inl hyr⟩

private theorem halfIn_snd (b : Bool) (p : half) :
    (halfIn b p).val.2 = circlePoint (angleReal b p.val.2) :=
  congrArg Prod.snd (halfIn_val b p)

private theorem halfIn_fst (b : Bool) (p : half) :
    (halfIn b p).val.1.val = p.val.1 / 2 :=
  congrArg Prod.fst (halfIn_val b p)

/-- Each half embeds in the cut cylinder. -/
theorem halfIn_injective (b : Bool) : Injective (halfIn b) := by
  intro p q h
  have hx := congrArg (fun w : cutPants => w.val.1.val) h
  have hy := congrArg (fun w : cutPants => w.val.2) h
  rw [halfIn_fst, halfIn_fst] at hx
  rw [halfIn_snd, halfIn_snd] at hy
  exact Subtype.ext (Prod.ext (by linarith) (half_angle_inj b p.property.2.1 q.property.2.1 hy))

/-- The two halves agree precisely along the three seam intervals,
which lie on the two extremal levels of the normalized angle. -/
theorem halfIn_cross (p q : half) :
    halfIn false p = halfIn true q ↔ p = q ∧ (p.val.2 = 0 ∨ p.val.2 = 1) := by
  constructor
  · intro h
    have hx := congrArg (fun w : cutPants => w.val.1.val) h
    have hy := congrArg (fun w : cutPants => w.val.2) h
    rw [halfIn_fst, halfIn_fst] at hx
    rw [halfIn_snd, halfIn_snd] at hy
    obtain ⟨hy', hb⟩ := half_angle_overlap p.property.2.1 q.property.2.1 hy
    exact ⟨Subtype.ext (Prod.ext (by linarith) hy'), hb⟩
  · rintro ⟨rfl, h⟩
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rw [halfIn_fst, halfIn_fst]
    · rw [halfIn_snd, halfIn_snd]
      rcases h with h | h
      · rw [h, angle_zero]
      · rw [h, angle_one]

private theorem angle_cover (θ : UnitAddCircle) :
    ∃ (b : Bool) (y : ℝ), y ∈ Icc (0 : ℝ) 1 ∧ circlePoint (angleReal b y) = θ := by
  have h : θ ∈ circlePoint '' Icc (1 / 4 : ℝ) (3 / 4) ∪
      circlePoint '' Icc (3 / 4 : ℝ) (1 / 4 + 1) :=
    (circle_interval_cover (1 / 4) (3 / 4)).symm ▸ mem_univ θ
  rcases h with ⟨z, hz, he⟩ | ⟨z, hz, he⟩
  · refine ⟨false, 2 * (3 / 4 - z), ⟨by linarith [hz.2], by linarith [hz.1]⟩, ?_⟩
    exact (congrArg circlePoint (show angleReal false (2 * (3 / 4 - z)) = z by
      change 3 / 4 - (2 * (3 / 4 - z)) / 2 = z; linarith)).trans he
  · refine ⟨true, 2 * (z - 3 / 4), ⟨by linarith [hz.1], by linarith [hz.2]⟩, ?_⟩
    exact (congrArg circlePoint (show angleReal true (2 * (z - 3 / 4)) = z by
      change 3 / 4 + (2 * (z - 3 / 4)) / 2 = z; linarith)).trans he

/-- The two marked halves cover the cut pants. -/
theorem halfIn_cover : range (halfIn false) ∪ range (halfIn true) = (univ : Set cutPants) := by
  apply eq_univ_of_forall
  rintro ⟨⟨x, θ⟩, hpunct⟩
  obtain ⟨b, y, hy, hθ⟩ := angle_cover θ
  have hp : (x, circlePoint (angleReal b y)) ∈ cutPants := by
    rw [hθ]
    exact hpunct
  let p : half := ⟨(2 * x.val, y), (mem_cutPants_iff b x hy).mp hp⟩
  have he : halfIn b p = (⟨(x, θ), hpunct⟩ : cutPants) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Subtype.ext
      rw [halfIn_fst]
      change (2 * x.val) / 2 = x.val
      linarith
    · exact (halfIn_snd b p).trans hθ
  cases b
  · exact Or.inl ⟨p, he⟩
  · exact Or.inr ⟨p, he⟩

end Bolza.HyperellipticQuotientG9SeparatorCutPantsDouble
