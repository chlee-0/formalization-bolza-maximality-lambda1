/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermiQuotient
import Mathlib.Tactic.Linarith

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval

open Set Function

abbrev circlePoint (x : ℝ) : UnitAddCircle := (x : UnitAddCircle)

theorem circlePoint_period (x : ℝ) : circlePoint (x + 1) = circlePoint x :=
  ((ThinPartFermiQuotient.circle_eq_iff x (x + 1)).mpr ⟨1, by simp⟩).symm

theorem circle_interval_cover (s t : ℝ) :
    circlePoint '' Icc s t ∪ circlePoint '' Icc t (s + 1) = univ := by
  apply eq_univ_of_forall
  intro x
  let a := AddCircle.equivIco (1 : ℝ) s x
  have h : (a.val : UnitAddCircle) = x := AddCircle.coe_equivIco
  rcases le_total a.val t with h₁ | h₂
  · exact Or.inl ⟨a.val, ⟨a.property.1, h₁⟩, h⟩
  · exact Or.inr ⟨a.val, ⟨h₂, a.property.2.le⟩, h⟩

theorem circle_interval_inj_left {s t : ℝ} (h : t < s + 1) :
    InjOn circlePoint (Icc s t) := by
  intro x hx y hy he
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico
    (a := s) (p := 1) ⟨hx.1, hx.2.trans_lt h⟩ ⟨hy.1, hy.2.trans_lt h⟩).mp he

theorem circle_interval_inj_right {s t : ℝ} (h : s < t) :
    InjOn circlePoint (Icc t (s + 1)) := by
  intro x hx y hy he
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc
    (a := s) (p := 1) ⟨h.trans_le hx.1, hx.2⟩ ⟨h.trans_le hy.1, hy.2⟩).mp he

theorem circle_intervals_meet {s t : ℝ} (hst : s < t) (hts : t < s + 1) :
    circlePoint '' Icc s t ∩ circlePoint '' Icc t (s + 1) = {circlePoint s, circlePoint t} := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, he⟩⟩
    by_cases hy' : y < s + 1
    · have hyx := (AddCircle.coe_eq_coe_iff_of_mem_Ico
        (a := s) (p := 1) ⟨hst.le.trans hy.1, hy'⟩ ⟨hx.1, hx.2.trans_lt hts⟩).mp he
      have ht : x = t := le_antisymm hx.2 (hyx ▸ hy.1)
      exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (congrArg circlePoint ht)))
    · have hyend : y = s + 1 := le_antisymm hy.2 (le_of_not_gt hy')
      have hs : circlePoint s = circlePoint x := (circlePoint_period s).symm.trans
        (by rw [← hyend]; exact he)
      exact mem_insert_iff.mpr (Or.inl hs.symm)
  · intro hz
    rcases mem_insert_iff.mp hz with rfl | hz
    · exact ⟨⟨s, ⟨le_rfl, hst.le⟩, rfl⟩, ⟨s + 1, ⟨hts.le, le_rfl⟩, circlePoint_period s⟩⟩
    · obtain rfl := mem_singleton_iff.mp hz
      exact ⟨⟨t, ⟨hst.le, le_rfl⟩, rfl⟩, ⟨t, ⟨le_rfl, hts.le⟩, rfl⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
