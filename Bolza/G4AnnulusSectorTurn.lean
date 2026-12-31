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

namespace Bolza.G4AnnulusSectorTurn

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalSectorIntervals

variable {S : Set UnitAddCircle}

/-- Use the common turn starting at the first middle mark, keeping the
given real coordinate on its closed sector interval. -/
def sectorTurn (M : PeriodMarks S) (j : Fin (M.length + 1))
    (x : sectorInterval M j) : unitInterval :=
  ⟨x.val - M.start, sub_nonneg.mpr (sector_interval_subset_turn M j x.property).1,
    by linarith only [(sector_interval_subset_turn M j x.property).2]⟩

theorem sectorTurn_continuous (M : PeriodMarks S) (j : Fin (M.length + 1)) :
    Continuous (sectorTurn M j) :=
  (continuous_subtypeVal.sub continuous_const).subtype_mk _

theorem sectorTurn_strictMono (M : PeriodMarks S) (j : Fin (M.length + 1)) :
    StrictMono (sectorTurn M j) := by
  intro x y h
  change x.val - M.start < y.val - M.start
  exact sub_lt_sub_right (show x.val < y.val from h) M.start

theorem circlePoint_sectorTurn (M : PeriodMarks S) (j : Fin (M.length + 1)) (x : sectorInterval M j) :
    circlePoint (M.start + (sectorTurn M j x).val) = circlePoint x.val := by
  apply congrArg circlePoint
  change M.start + (x.val - M.start) = x.val
  linarith

/-- The selected outer chart runs in increasing order on the common
turn. Its inverse preserves every original cuff-slot parameter. -/
theorem sectorTurn_affineChart_strictMono (M : PeriodMarks S) (j : Fin (M.length + 1))
    (e : unitInterval ≃ₜ sectorInterval M j)
    (he : ∀ t, (e t).val = Path.segment (M.cuts j.castSucc) (M.cuts j.succ) t) :
    StrictMono (sectorTurn M j ∘ e) := by
  apply (sectorTurn_strictMono M j).comp
  intro t u htu
  change (e t).val < (e u).val
  rw [he, he]
  have hcuts := M.cuts_strictMono (show j.castSucc < j.succ from Fin.castSucc_lt_succ)
  have ht : t.val < u.val := htu
  simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul]
  nlinarith only [mul_pos (sub_pos.mpr ht) (sub_pos.mpr hcuts)]

end Bolza.G4AnnulusSectorTurn
