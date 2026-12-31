/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalChamberSeamReadout
public import Bolza.CutMeshPlanarNormalChamberSectorOrder
import all Bolza.CutMeshPlanarNormalFineChamberLifts

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalChamberFineOrder

open Set
open PaperSkeleton.BersDraft.CutMeshExistPeriodMarks
open PaperSkeleton.BersDraft.CutMeshExistPeriodGaps
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalFineChamberLifts
open CutMeshPlanarNormalFrontierSubdivision CutMeshPlanarNormalPeriodGapPaths

variable {S U : Set ℂ}

/-- The fine subdivision carries the original marked chart and its cyclic order. -/
def orderedFrontierSubdivision (N : ChamberSectorOrder S U) (hn : 0 < N.marks.length) :
    FrontierSubdivision S where
  length := N.marks.length
  positive := hn
  mark i := (N.chart (circlePoint (N.marks.point i))).val
  mark_injective := fun _ _ h =>
    period_point_injective N.marks (N.chart.injective (Subtype.ext h))
  arc := chamberSectorPath N
  arc_injective := by
    intro i t u h
    have he : (N.chart (gapPath N.marks i t)).val = (N.chart (gapPath N.marks i u)).val := h
    exact gapPath_injective N.marks hn i (N.chart.injective (Subtype.ext he))
  cover := chamber_sector_closed_cover N
  open_avoids_marks := by
    intro i
    apply Set.disjoint_left.mpr
    intro z hz hm
    have hout : z ∈ frontier S \ U := by
      rw [← chamber_sector_open_cover N]
      exact mem_iUnion.mpr ⟨i, hz⟩
    obtain ⟨j, rfl⟩ := hm
    exact hout.2 (N.marks.point_mem j)
  open_disjoint := by
    intro i j hij
    change Disjoint (chamberSectorPath N i '' Ioo (0 : unitInterval) 1)
      (chamberSectorPath N j '' Ioo (0 : unitInterval) 1)
    rw [chamber_sector_open_range, chamber_sector_open_range]
    apply Set.disjoint_left.mpr
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy : y = x := N.chart.injective (Subtype.ext he)
    exact Set.disjoint_left.mp (gaps_pairwise_disjoint N.marks hij) hx (hxy ▸ hy)

theorem orderedFrontierSubdivision_mark_cover
    (N : ChamberSectorOrder S U) (hn : 0 < N.marks.length) :
    U ∩ frontier S ⊆ range (orderedFrontierSubdivision N hn).mark := by
  rintro z ⟨hz, hs⟩
  let x := N.chart.symm ⟨z, hs⟩
  have hx : (N.chart x).val = z :=
    congrArg (fun v : frontier S => v.val) (N.chart.apply_symm_apply ⟨z, hs⟩)
  have hm : x ∈ (fun u => (N.chart u).val) ⁻¹' U := by
    change (N.chart x).val ∈ U
    rwa [hx]
  rw [← N.marks.covers] at hm
  obtain ⟨i, hi⟩ := hm
  exact ⟨i, (congrArg (fun u => (N.chart u).val) hi).trans hx⟩

/-- Add the transverse contact marks and keep the original angular parameter. -/
theorem exists_anchored_frontier_subdivision {S middle marks : Set ℂ}
    (D : ChamberSectorOrder S middle) (hmarks : marks.Finite) (hmiddle : middle.Finite) :
    ∃ (U : Set ℂ) (N : ChamberSectorOrder S U) (hn : 0 < N.marks.length),
      N.chart = D.chart ∧ N.marks.start = D.marks.start ∧
      middle ⊆ U ∧ marks ∩ frontier S ⊆ range (orderedFrontierSubdivision N hn).mark := by
  obtain ⟨U, N, hchart, hstart, hmid, hsub, hn⟩ :=
    exists_anchored_fine_order D marks hmarks hmiddle
  exact ⟨U, N, hn, hchart, hstart, hmid, fun _ h =>
    orderedFrontierSubdivision_mark_cover N hn ⟨hsub h.1, h.2⟩⟩

end Bolza.CutMeshPlanarNormalChamberFineOrder
