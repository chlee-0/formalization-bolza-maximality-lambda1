/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSectorEndIntervals

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalAngularSectorIncidence

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalSectorEndIntervals CutMeshPlanarNormalSectorIntervals

variable {S : Set UnitAddCircle}

private theorem earlier_sector_end_le_start (M : PeriodMarks S)
    {i j : Fin (M.length + 1)} (h : i < j) :
    (sectorEnd M i).val ≤ (sectorStart M j).val := by
  apply M.cuts_strictMono.monotone
  change i.val + 1 ≤ j.val
  change i.val < j.val at h
  omega

theorem sector_eq_start_of_turn_start (M : PeriodMarks S) (i : Fin (M.length + 1))
    {x : sectorInterval M i} (hx : x.val = M.start) : x = sectorStart M i :=
  Subtype.ext (le_antisymm
    (hx.trans_le (sector_interval_subset_turn M i (sectorStart M i).property).1) x.property.1)

theorem sector_eq_end_of_turn_end (M : PeriodMarks S) (i : Fin (M.length + 1))
    {x : sectorInterval M i} (hx : x.val = M.start + 1) : x = sectorEnd M i :=
  Subtype.ext (le_antisymm x.property.2
    ((sector_interval_subset_turn M i (sectorEnd M i).property).2.trans_eq hx.symm))

private theorem ordered_sector_contact (M : PeriodMarks S) {i j : Fin (M.length + 1)}
    (hij : i < j) {x : sectorInterval M i} {y : sectorInterval M j} (h : x.val = y.val) :
    x = sectorEnd M i ∧ y = sectorStart M j := by
  have hle := earlier_sector_end_le_start M hij
  exact ⟨Subtype.ext (le_antisymm x.property.2 (hle.trans (y.property.1.trans_eq h.symm))),
    Subtype.ext (le_antisymm (h.symm.trans_le (x.property.2.trans hle)) y.property.1)⟩

/-- Distinct sectors can meet in projection only at an incoming and an
outgoing endpoint. The wrap at the end of the turn is included. -/
theorem distinct_sectors_contact (M : PeriodMarks S) {i j : Fin (M.length + 1)}
    (hij : i ≠ j) {x : sectorInterval M i} {y : sectorInterval M j}
    (h : circlePoint x.val = circlePoint y.val) :
    (x = sectorEnd M i ∧ y = sectorStart M j) ∨
      (x = sectorStart M i ∧ y = sectorEnd M j) := by
  rcases (closed_turn_fibre M.start (sector_interval_subset_turn M i x.property)
    (sector_interval_subset_turn M j y.property)).mp h with he | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact Or.inl (ordered_sector_contact M hlt he)
    · obtain ⟨hy, hx⟩ := ordered_sector_contact M hlt he.symm
      exact Or.inr ⟨hx, hy⟩
  · exact Or.inr ⟨sector_eq_start_of_turn_start M i hx, sector_eq_end_of_turn_end M j hy⟩
  · exact Or.inl ⟨sector_eq_end_of_turn_end M i hx, sector_eq_start_of_turn_start M j hy⟩

end Bolza.CutMeshPlanarNormalAngularSectorIncidence
