/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSectorRefinement

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalSectorEndIntervals

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open CutMeshPlanarNormalSectorIntervals CutMeshPlanarNormalSectorRefinement

variable {S T : Set UnitAddCircle}

def sectorStart (M : PeriodMarks S) (i : Fin (M.length + 1)) : sectorInterval M i :=
  ⟨M.cuts i.castSucc, le_rfl, (M.cuts_strictMono Fin.castSucc_lt_succ).le⟩

def sectorEnd (M : PeriodMarks S) (i : Fin (M.length + 1)) : sectorInterval M i :=
  ⟨M.cuts i.succ, (M.cuts_strictMono Fin.castSucc_lt_succ).le, le_rfl⟩

/-- A coarse start and end belong to fine intervals with the same
respective starts and ends, including at the end of the whole turn. -/
theorem refined_sector_endpoint_intervals (M : PeriodMarks S) (N : PeriodMarks T)
    (hST : S ⊆ T) (hstart : N.start = M.start) (i : Fin (M.length + 1)) :
    (∃ j, sectorInterval N j ⊆ sectorInterval M i ∧
      (sectorStart N j).val = (sectorStart M i).val) ∧
    (∃ j, sectorInterval N j ⊆ sectorInterval M i ∧
      (sectorEnd N j).val = (sectorEnd M i).val) := by
  have hcover := refined_intervals_cover_sector M N hST hstart i
  have hmem (x : ℝ) (hx : x ∈ sectorInterval M i) :
      x ∈ ⋃ j : {j // sectorInterval N j ⊆ sectorInterval M i}, sectorInterval N j.val :=
    (congrArg (fun V : Set ℝ => x ∈ V) hcover).mpr hx
  obtain ⟨l, hl⟩ := mem_iUnion.mp (hmem _ (sectorStart M i).property)
  obtain ⟨r, hr⟩ := mem_iUnion.mp (hmem _ (sectorEnd M i).property)
  exact ⟨⟨l.val, l.property, le_antisymm hl.1 (l.property (sectorStart N l.val).property).1⟩,
    ⟨r.val, r.property, le_antisymm (r.property (sectorEnd N r.val).property).2 hr.2⟩⟩

end Bolza.CutMeshPlanarNormalSectorEndIntervals
