/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalSectorIntervals
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorTurnWave44

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalSectorIntervals
open PeakMarkedChart.AnnularSlit (angle)

variable {S : Set UnitAddCircle}

/-- Express a sector in the one closed turn starting at the first
middle mark. The two ends of that turn retain distinct representatives. -/
def sectorTurn (M : PeriodMarks S) (j : Fin (M.length + 1))
    (E : unitInterval ≃ₜ ↥(sectorInterval M j)) (t : unitInterval) : unitInterval := by
  have h := sector_interval_subset_turn M j (E t).property
  exact ⟨(E t).val - M.start, sub_nonneg.mpr h.1, by linarith only [h.2]⟩

theorem sectorTurn_continuous (M : PeriodMarks S) (j : Fin (M.length + 1))
    (E : unitInterval ≃ₜ ↥(sectorInterval M j)) :
    Continuous (sectorTurn M j E) :=
  ((continuous_subtypeVal.comp E.continuous).sub continuous_const).subtype_mk _

theorem sectorTurn_strictMono (M : PeriodMarks S) (j : Fin (M.length + 1))
    (E : unitInterval ≃ₜ ↥(sectorInterval M j))
    (he : ∀ t, (E t).val = Path.segment (M.cuts j.castSucc) (M.cuts j.succ) t) :
    StrictMono (sectorTurn M j E) := by
  intro s t h
  change (E s).val - M.start < (E t).val - M.start
  rw [he s, he t]
  apply sub_lt_sub_right
  have hcuts := M.cuts_strictMono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  have hpos := mul_pos (sub_pos.mpr hcuts) (sub_pos.mpr (show s.val < t.val from h))
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul]
  nlinarith only [hpos]

theorem sectorTurn_angle (M : PeriodMarks S) (j : Fin (M.length + 1))
    (E : unitInterval ≃ₜ ↥(sectorInterval M j)) (t : unitInterval) :
    circlePoint M.start + angle (sectorTurn M j E t) = circlePoint (E t).val := by
  change circlePoint M.start + circlePoint ((E t).val - M.start) = _
  rw [← AddCircle.coe_add]
  exact congrArg circlePoint (by linarith)

theorem sectorTurn_cover (M : PeriodMarks S)
    (E : ∀ j, unitInterval ≃ₜ ↥(sectorInterval M j)) (x : unitInterval) :
    ∃ j u, sectorTurn M j (E j) u = x := by
  have hx : M.start + x.val ∈ Icc M.start (M.start + 1) :=
    ⟨le_add_of_nonneg_right x.property.1, by linarith only [x.property.2]⟩
  rw [← sector_intervals_cover_turn M] at hx
  obtain ⟨j, hj⟩ := mem_iUnion.mp hx
  obtain ⟨u, hu⟩ := (E j).surjective ⟨M.start + x.val, hj⟩
  refine ⟨j, u, Subtype.ext ?_⟩
  change (E j u).val - M.start = x.val
  rw [hu]
  change M.start + x.val - M.start = x.val
  linarith

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorTurnWave44
