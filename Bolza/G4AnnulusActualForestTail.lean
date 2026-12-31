/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusActualForestBank
public import Bolza.G4AnnulusActualTailParameter
public import Bolza.CutMeshPlanarNormalRimSlotCover
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusActualForestTail

open Set Metric Topology Convexity
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.HyperellipticQuotientSphereTwoCells (Disk)
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalEndpoint CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRimSlotCover
open G4AnnulusActualForestBank G4AnnulusActualTailParameter G4AnnulusForestSlotCoordinates

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}

def actualForestTail (B : ActualBandCharts T removed) (i : MeshBand T removed)
    (right side : Bool) (t : unitInterval) : Disk :=
  ⟨roundSlot T.cells B.disk B.rim (bankSlot B i right)
      (edgeInterval.symm ((bankMap B i right).symm (tailParameter side t))),
    sphere_subset_closedBall (roundSlot_mem_sphere T.cells B.disk B.rim _ _)⟩

theorem actualForestTail_rim (B : ActualBandCharts T removed) (i : MeshBand T removed)
    (right side : Bool) (t : unitInterval) : (actualForestTail B i right side t).val ∈ sphere (0 : ℂ) 1 :=
  roundSlot_mem_sphere T.cells B.disk B.rim _ _

theorem actualForestTail_continuous (B : ActualBandCharts T removed) (i : MeshBand T removed)
    (right side : Bool) : Continuous (actualForestTail B i right side) :=
  ((roundSlot_continuous T.cells B.disk B.rim (bankSlot B i right)).comp
    (edgeInterval.symm.continuous.comp ((bankMap B i right).symm.continuous.comp
      (tailParameter_continuous side)))).subtype_mk _

theorem actualForestTail_corner (B : ActualBandCharts T removed) (i : MeshBand T removed)
    (right side : Bool) :
    actualForestTail B i right side 0 =
      outerBandPoint B.rect i (bankBit B i right) ((B.window i).levels.symm (tailCorner side)) := by
  let l := (B.window i).levels.symm (tailCorner side)
  apply Subtype.ext
  change roundSlot T.cells B.disk B.rim (bankSlot B i right)
    (edgeInterval.symm ((bankMap B i right).symm (tailParameter side 0))) = _
  have h : bankMap B i right (bankParam B i right l) = tailParameter side 0 := by
    rw [bankParam_match, tailParameter_corner]
    change windowParameter ((B.window i).levels ((B.window i).levels.symm (tailCorner side))) = _
    rw [(B.window i).levels.apply_symm_apply]
  have hp := ((bankMap B i right).symm_apply_apply (bankParam B i right l)).symm
  rw [h] at hp
  rw [← hp]
  exact (outerBandPoint_actual B i right l).symm

theorem actualForestTail_flag (B : ActualBandCharts T removed) (i : MeshBand T removed)
    (right side : Bool) :
    (actualForestTail B i right side 1).val = roundSlot T.cells B.disk B.rim
      (bankSlot B i right) (StdSimplex.single (if side then 1 else 0)) := by
  change roundSlot T.cells B.disk B.rim (bankSlot B i right)
    (edgeInterval.symm ((bankMap B i right).symm (tailParameter side 1))) = _
  have h := (bankMap B i right).symm_apply_apply (if side then 1 else 0)
  rw [bankMap_end] at h
  rw [tailParameter_end, h]
  cases side
  · exact congrArg (roundSlot T.cells B.disk B.rim (bankSlot B i right))
      ((congrArg edgeInterval.symm edgeInterval_single_zero.symm).trans (edgeInterval.symm_apply_apply _))
  · exact congrArg (roundSlot T.cells B.disk B.rim (bankSlot B i right))
      ((congrArg edgeInterval.symm edgeInterval_single_one.symm).trans (edgeInterval.symm_apply_apply _))

/-- Every noninitial point of the actual rim tail is outside all
closed bands. Only its first point is a window corner. -/
theorem actualForestTail_off_bands (B : ActualBandCharts T removed)
    (D : DualTree T.mesh Finset.univ removed) (i : MeshBand T removed)
    (right side : Bool) {t : unitInterval} (ht : t ≠ 0) (j : MeshBand T removed) :
    (actualForestTail B i right side t).val ∉ closedBand
      (roundPoint (circleMidpoint T.cells B.disk B.rim (B.left j)))
      (roundPoint (circleMidpoint T.cells B.disk B.rim (B.right j))) (B.window j).width := by
  let s := bankSlot B i right
  let u := (bankMap B i right).symm (tailParameter side t)
  change roundSlot T.cells B.disk B.rim s (edgeInterval.symm u) ∉ _
  by_cases he : i = j
  · subst j
    intro hin
    obtain ⟨l, hl⟩ := (original_bank_window_iff B D i right u).mp hin
    change bankMap B i right ((bankMap B i right).symm (tailParameter side t)) = _ at hl
    rw [(bankMap B i right).apply_symm_apply] at hl
    exact tailParameter_off_window side ht ((B.window i).levels l) hl
  · have hleft : s ≠ B.left j := by
      intro h
      exact he (Subtype.ext ((bankSlot_label B i right).symm.trans
        ((congrArg slotLabel h).trans (B.pairs j).2.1)))
    have hright : s ≠ B.right j := by
      intro h
      exact he (Subtype.ext ((bankSlot_label B i right).symm.trans
        ((congrArg slotLabel h).trans (B.pairs j).2.2)))
    exact roundSlot_avoids_other_band T.cells B.disk B.rim _ _ (B.window j) hleft hright _

theorem actualForestMidpoint_readout (B : ActualBandCharts T removed)
    (s : RetainedSlot T.mesh removed)
    (hs : slotLabel s ∈ PaperSkeleton.BersDraft.CutMeshEqualityPantsForest.forestEdges T.mesh removed) :
    ∃ (i : MeshBand T removed) (bit : Bool) (l : LevelInterval (B.window i).width),
      l ∈ bandLevelInterior (B.window i).width ∧
        (outerBandPoint B.rect i bit l).val = roundSlot T.cells B.disk B.rim s midpoint := by
  obtain ⟨i, right, hslot⟩ := forestSlot_in_bank_family B s hs
  let l := levelZero (B.window i).positive
  have hl : l ∈ bandLevelInterior (B.window i).width :=
    ⟨(neg_lt_zero.mpr (B.window i).positive).ne', (B.window i).positive.ne⟩
  refine ⟨i, bankBit B i right, l, hl, ?_⟩
  have hparam : bankParam B i right l = edgeInterval midpoint := by
    cases right
    · exact (B.window i).left_midpoint
    · exact (B.window i).right_midpoint
  rw [outerBandPoint_actual, hparam, edgeInterval.symm_apply_apply, hslot]

end Bolza.G4AnnulusActualForestTail
