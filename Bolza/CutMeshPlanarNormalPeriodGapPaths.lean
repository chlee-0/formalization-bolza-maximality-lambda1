/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalPeriodGapPaths

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval

variable {S : Set UnitAddCircle}

/-- The upper cut of a gap returns to the first mark at the end of the period. -/
theorem gap_target (M : PeriodMarks S) (i : Fin (M.length + 1)) :
    circlePoint (M.cuts i.succ) = circlePoint (M.point (finRotate (M.length + 1) i)) := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.succ_last, M.cuts_last, finRotate_last, M.first, circlePoint_period]
  · have hj : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    have hrot : finRotate (M.length + 1) j.castSucc = j.succ := finRotate_of_lt j.isLt
    rw [hj, PeriodMarks.cuts, Fin.snoc_castSucc, hrot]

private theorem gap_short (M : PeriodMarks S) (hM : 0 < M.length)
    (i : Fin (M.length + 1)) : M.cuts i.succ < M.cuts i.castSucc + 1 := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have hj : (0 : Fin (M.length + 2)) < (Fin.last M.length).castSucc := by
      change 0 < M.length
      exact hM
    have hs := M.cuts_strictMono hj
    rw [M.cuts_first] at hs
    rw [Fin.succ_last, M.cuts_last]
    simpa only [add_comm (1 : ℝ)] using add_lt_add_right hs 1
  · have hj : j.castSucc.succ = j.succ.castSucc := Fin.ext rfl
    have hs := (M.inPeriod j.succ).2
    have hl := (M.inPeriod j.castSucc).1
    have hcut (k : Fin (M.length + 1)) : M.cuts k.castSucc = M.point k := by
      rw [PeriodMarks.cuts, Fin.snoc_castSucc]
    rw [hj, hcut, hcut]
    have hle : M.start + 1 ≤ M.point j.castSucc + 1 := by
      simpa only [add_comm (1 : ℝ)] using add_le_add_right hl 1
    exact hs.trans_le hle

/-- The linearly parametrized gap as a path with cyclic endpoints. -/
def gapPath (M : PeriodMarks S) (i : Fin (M.length + 1)) :
    Path (circlePoint (M.point i)) (circlePoint (M.point (finRotate (M.length + 1) i))) where
  toFun t := circlePoint (Path.segment (M.cuts i.castSucc) (M.cuts i.succ) t)
  continuous_toFun := (AddCircle.continuous_mk' (1 : ℝ)).comp
    (Path.segment (M.cuts i.castSucc) (M.cuts i.succ)).continuous
  source' := by
    change circlePoint (Path.segment (M.cuts i.castSucc) (M.cuts i.succ) 0) = _
    rw [Path.source, PeriodMarks.cuts, Fin.snoc_castSucc]
  target' := by
    change circlePoint (Path.segment (M.cuts i.castSucc) (M.cuts i.succ) 1) = _
    rw [Path.target, gap_target]

theorem gapPath_injective (M : PeriodMarks S) (hM : 0 < M.length)
    (i : Fin (M.length + 1)) : Function.Injective (gapPath M i) := by
  have hlt := M.cuts_strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  let P := Path.segment (M.cuts i.castSucc) (M.cuts i.succ)
  have hP (x : unitInterval) : P x ∈ Icc (M.cuts i.castSucc) (M.cuts i.succ) := by
    have h : P x ∈ range P := mem_range_self x
    rwa [show range P = Icc (M.cuts i.castSucc) (M.cuts i.succ) by
      rw [Path.range_segment, segment_eq_Icc hlt.le]] at h
  intro x y h
  exact Path.segment_injective_of_ne hlt.ne
    (circle_interval_inj_left (gap_short M hM i) (hP x) (hP y) h)

theorem gapPath_open_image (M : PeriodMarks S) (i : Fin (M.length + 1)) :
    gapPath M i '' Ioo (0 : unitInterval) 1 = gap M i := by
  have hlt := M.cuts_strictMono (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
  let P := Path.segment (M.cuts i.castSucc) (M.cuts i.succ)
  have hP : P '' Ioo (0 : unitInterval) 1 = Ioo (M.cuts i.castSucc) (M.cuts i.succ) := by
    have hinj : Function.Injective P := Path.segment_injective_of_ne hlt.ne
    rw [show Ioo (0 : unitInterval) 1 = Ico 0 1 ∩ Ioc 0 1 by
      ext x
      constructor
      · exact fun h => ⟨⟨h.1.le, h.2⟩, ⟨h.1, h.2.le⟩⟩
      · exact fun h => ⟨h.2.1, h.1.2⟩,
      image_inter hinj, segment_image_Ico hlt, segment_image_Ioc hlt]
    ext x
    constructor
    · exact fun h => ⟨h.2.1, h.1.2⟩
    · exact fun h => ⟨⟨h.1.le, h.2⟩, ⟨h.1, h.2.le⟩⟩
  change (fun t : unitInterval => circlePoint (P t)) '' Ioo (0 : unitInterval) 1 =
    circlePoint '' Ioo (M.cuts i.castSucc) (M.cuts i.succ)
  rw [← image_image circlePoint (fun t : unitInterval => P t), hP]

theorem period_point_injective (M : PeriodMarks S) :
    Function.Injective (fun i => circlePoint (M.point i)) := by
  intro i j h
  exact M.strictMono_point.injective
    ((AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (M.inPeriod i) (M.inPeriod j)).mp h)

end Bolza.CutMeshPlanarNormalPeriodGapPaths
