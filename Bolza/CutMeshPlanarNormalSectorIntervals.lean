/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalPeriodGapPaths
public import Bolza.PeakMarkedChart.AnnularSlit
import all Bolza.PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Homeomorph.Lemmas

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSectorIntervals

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalPeriodGapPaths
open PeakMarkedChart.AnnularSlit (angle angle_eq_iff)

variable {S : Set UnitAddCircle}

/-- The real closed interval associated to one sector of a marked turn. -/
def sectorInterval (M : PeriodMarks S) (i : Fin (M.length + 1)) : Set ℝ :=
  Icc (M.cuts i.castSucc) (M.cuts i.succ)

theorem sector_interval_subset_turn (M : PeriodMarks S) (i : Fin (M.length + 1)) :
    sectorInterval M i ⊆ Icc M.start (M.start + 1) := by
  have h₀ := M.cuts_strictMono.monotone (Fin.zero_le i.castSucc)
  have h₁ := M.cuts_strictMono.monotone (Fin.le_last i.succ)
  rw [M.cuts_first] at h₀
  rw [M.cuts_last] at h₁
  exact fun _ h => ⟨h₀.trans h.1, h.2.trans h₁⟩

theorem sector_intervals_cover_turn (M : PeriodMarks S) :
    (⋃ i, sectorInterval M i) = Icc M.start (M.start + 1) := by
  apply Subset.antisymm
  · exact iUnion_subset (sector_interval_subset_turn M)
  · intro t ht
    by_cases hc : t ∈ range M.cuts
    · obtain ⟨k, rfl⟩ := hc
      refine Fin.lastCases ?_ (fun j => ?_) k
      · refine mem_iUnion.mpr ⟨Fin.last M.length, ?_⟩
        change M.cuts (Fin.last M.length).castSucc ≤ M.cuts (Fin.last (M.length + 1)) ∧
          M.cuts (Fin.last (M.length + 1)) ≤ M.cuts (Fin.last M.length).succ
        rw [Fin.succ_last]
        exact ⟨M.cuts_strictMono.monotone (Fin.castSucc_lt_last _).le, le_rfl⟩
      · exact mem_iUnion.mpr ⟨j, le_rfl, (M.cuts_strictMono Fin.castSucc_lt_succ).le⟩
    · have h₀ : M.start < t := lt_of_le_of_ne ht.1
        (fun h => hc ⟨0, M.cuts_first.trans h⟩)
      have h₁ : t < M.start + 1 := lt_of_le_of_ne ht.2
        (fun h => hc ⟨Fin.last _, M.cuts_last.trans h.symm⟩)
      obtain ⟨i, hi⟩ := exists_gap_interval M h₀ h₁ hc
      exact mem_iUnion.mpr ⟨i, hi.1.le, hi.2.le⟩

theorem sector_path_range (M : PeriodMarks S) (i : Fin (M.length + 1)) :
    range (gapPath M i) = circlePoint '' sectorInterval M i := by
  let P := Path.segment (M.cuts i.castSucc) (M.cuts i.succ)
  have hlt := M.cuts_strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have hr : range P = sectorInterval M i := by
    rw [show range P = segment ℝ (M.cuts i.castSucc) (M.cuts i.succ) from Path.range_segment _ _,
      segment_eq_Icc hlt.le] <;> rfl
  change range (circlePoint ∘ P) = _
  rw [range_comp, hr]

theorem exists_sector_interval_chart (M : PeriodMarks S) (i : Fin (M.length + 1)) :
    ∃ E : unitInterval ≃ₜ sectorInterval M i, ∀ t, (E t).val =
      Path.segment (M.cuts i.castSucc) (M.cuts i.succ) t := by
  let P := Path.segment (M.cuts i.castSucc) (M.cuts i.succ)
  have hlt := M.cuts_strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  have hr : range P = sectorInterval M i := by
    rw [show range P = segment ℝ (M.cuts i.castSucc) (M.cuts i.succ) from Path.range_segment _ _,
      segment_eq_Icc hlt.le] <;> rfl
  let g (t : unitInterval) : sectorInterval M i :=
    ⟨P t, by rw [← hr]; exact mem_range_self t⟩
  have hi : Function.Injective g := fun _ _ h =>
    Path.segment_injective_of_ne hlt.ne (congrArg (fun x : sectorInterval M i => x.val) h)
  have hs : Function.Surjective g := by
    intro x
    have hx : x.val ∈ range P := by rw [hr]; exact x.property
    obtain ⟨t, ht⟩ := hx
    exact ⟨t, Subtype.ext ht⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g ⟨hi, hs⟩)
    (P.continuous.subtype_mk _), fun _ => rfl⟩

/-- In a full closed turn only its first and last coordinates can
be distinct and project to the same angle. -/
theorem closed_turn_fibre (d : ℝ) {x y : ℝ}
    (hx : x ∈ Icc d (d + 1)) (hy : y ∈ Icc d (d + 1)) :
    circlePoint x = circlePoint y ↔ x = y ∨
      (x = d ∧ y = d + 1) ∨ (x = d + 1 ∧ y = d) := by
  let coord (z : ℝ) (hz : z ∈ Icc d (d + 1)) : unitInterval :=
    ⟨z - d, sub_nonneg.mpr hz.1, by linarith only [hz.2]⟩
  have hcoord (z : ℝ) (hz : z ∈ Icc d (d + 1)) :
      circlePoint z = circlePoint d + angle (coord z hz) := by
    change circlePoint z = circlePoint d + circlePoint (z - d)
    rw [← AddCircle.coe_add]
    exact congrArg circlePoint (by linarith)
  constructor
  · intro h
    have he : angle (coord x hx) = angle (coord y hy) := add_left_cancel
      ((hcoord x hx).symm.trans (h.trans (hcoord y hy)))
    rcases (angle_eq_iff _ _).mp he with hxy | ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩
    · have hv := congrArg (fun u : unitInterval => u.val) hxy
      change x - d = y - d at hv
      exact Or.inl (by linarith only [hv])
    · have hv := congrArg (fun u : unitInterval => u.val) h₀
      have hw := congrArg (fun u : unitInterval => u.val) h₁
      change x - d = 0 at hv
      change y - d = 1 at hw
      exact Or.inr (Or.inl ⟨by linarith only [hv], by linarith only [hw]⟩)
    · have hv := congrArg (fun u : unitInterval => u.val) h₁
      have hw := congrArg (fun u : unitInterval => u.val) h₀
      change x - d = 1 at hv
      change y - d = 0 at hw
      exact Or.inr (Or.inr ⟨by linarith only [hv], by linarith only [hw]⟩)
  · rintro (he | ⟨hx₀, hy₁⟩ | ⟨hx₁, hy₀⟩)
    · exact congrArg circlePoint he
    · exact (congrArg circlePoint hx₀).trans
        ((circlePoint_period d).symm.trans (congrArg circlePoint hy₁).symm)
    · exact (congrArg circlePoint hx₁).trans
        ((circlePoint_period d).trans (congrArg circlePoint hy₀).symm)

end Bolza.CutMeshPlanarNormalSectorIntervals
