/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
public import Bolza.CutMeshPlanarNormalBandSourceDisk
import all Bolza.CutMeshPlanarNormalBandSlotTrace
import all Bolza.CutMeshPlanarNormalPairMidpoints

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusActualForestBank

open Set Metric
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshSideAdapter PaperSkeleton.BersDraft.CutMeshSideData
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open CutMeshPlanarNormalBandDepth CutMeshPlanarNormalBandSlotTrace
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalCircleChords CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalPairMidpoints

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}

def bankSlot (B : ActualBandCharts T removed) (i : MeshBand T removed) (right : Bool) :
    RetainedSlot T.mesh removed := if right then B.right i else B.left i

def bankMap (B : ActualBandCharts T removed) (i : MeshBand T removed) (right : Bool) :
    unitInterval ≃ₜ unitInterval := if right then (B.window i).rightMap else (B.window i).leftMap

def bankParam (B : ActualBandCharts T removed) (i : MeshBand T removed) (right : Bool) :
    LevelInterval (B.window i).width → unitInterval :=
  if right then (B.window i).rightParam else (B.window i).leftParam

private def rimSide (B : ActualBandCharts T removed) (i : MeshBand T removed) (right : Bool) :
    unitInterval := if right then B.rightSide i else B.leftSide i

/-- The Boolean depth label of the selected original left or right slot. -/
@[no_expose] def bankBit (B : ActualBandCharts T removed) (i : MeshBand T removed) (right : Bool) : Bool := by
  classical
  exact if rimSide B i right = 0 then false else true

theorem bankSlot_label (B : ActualBandCharts T removed) (i : MeshBand T removed) (right : Bool) :
    slotLabel (bankSlot B i right) = i.val := by
  cases right
  · exact (B.pairs i).2.1
  · exact (B.pairs i).2.2

theorem forestSlot_in_bank_family (B : ActualBandCharts T removed)
    (s : RetainedSlot T.mesh removed) (hs : slotLabel s ∈ forestEdges T.mesh removed) :
    ∃ (i : MeshBand T removed) (right : Bool), bankSlot B i right = s := by
  let i : MeshBand T removed := ⟨slotLabel s, hs⟩
  have hl : slotLabel (B.left i) = slotLabel s := (B.pairs i).2.1
  have hr : slotLabel (B.right i) = slotLabel s := (B.pairs i).2.2
  rcases pair_slot_cases (B.pairs i).1 (hl.trans hr.symm) (hl.symm ▸ hs) (r := s) hl.symm with h | h
  · exact ⟨i, false, Subtype.ext h.symm⟩
  · exact ⟨i, true, Subtype.ext h.symm⟩

theorem bankMap_end (B : ActualBandCharts T removed) (i : MeshBand T removed) (right side : Bool) :
    bankMap B i right (if side then 1 else 0) = if side then 1 else 0 := by
  cases right <;> cases side
  · exact (B.window i).left_zero
  · exact (B.window i).left_one
  · exact (B.window i).right_zero
  · exact (B.window i).right_one

theorem bankParam_match (B : ActualBandCharts T removed) (i : MeshBand T removed) (right : Bool)
    (t : LevelInterval (B.window i).width) :
    bankMap B i right (bankParam B i right t) = windowParameter ((B.window i).levels t) := by
  cases right
  · exact (B.window i).left_match t
  · exact (B.window i).right_match t

private theorem depth_zero_eq_rimSide (B : ActualBandCharts T removed)
    (i : MeshBand T removed) (right : Bool) :
    bandDepth (bankBit B i right) 0 = rimSide B i right := by
  classical
  have h : rimSide B i right = 0 ∨ rimSide B i right = 1 := by
    cases right
    · exact (B.sides i).1
    · exact (B.sides i).2.1
  rcases h with h | h
  · rw [bankBit, if_pos h, h]
    exact bandDepth_zero false
  · have hn : rimSide B i right ≠ 0 := fun he => one_ne_zero (h.symm.trans he)
    rw [bankBit, if_neg hn, h]
    exact bandDepth_zero true

theorem outerBandPoint_actual (B : ActualBandCharts T removed) (i : MeshBand T removed)
    (right : Bool) (t : LevelInterval (B.window i).width) :
    (outerBandPoint B.rect i (bankBit B i right) t).val =
      roundSlot T.cells B.disk B.rim (bankSlot B i right) (edgeInterval.symm (bankParam B i right t)) := by
  change (B.rect i (t, bandDepth (bankBit B i right) 0)).val = _
  rw [depth_zero_eq_rimSide]
  cases right
  · exact (B.outside i t).1
  · exact (B.outside i t).2

theorem original_bank_window_iff (B : ActualBandCharts T removed)
    (D : PaperSkeleton.BersDraft.CutMeshDualTree.DualTree T.mesh Finset.univ removed)
    (i : MeshBand T removed) (right : Bool) (u : unitInterval) :
    roundSlot T.cells B.disk B.rim (bankSlot B i right) (edgeInterval.symm u) ∈
        closedBand (roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
          (roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i))) (B.window i).width ↔
      ∃ t, bankMap B i right u = windowParameter ((B.window i).levels t) := by
  let W := B.window i
  cases right
  · exact slot_trace_iff T.cells D B.disk B.rim (B.left i) (B.right i) (B.pairs i).1
      W.leftParam W.rightParam W.levels W.leftMap W.rightMap W.right_zero W.right_one
      W.left_match W.right_match _ W.trace_exact u
  · apply slot_trace_iff T.cells D B.disk B.rim (B.right i) (B.left i) (B.pairs i).1.symm
      W.rightParam W.leftParam W.levels W.rightMap W.leftMap W.left_zero W.left_one
      W.right_match W.left_match _ _ u
    rw [union_comm]
    exact W.trace_exact

end Bolza.G4AnnulusActualForestBank
