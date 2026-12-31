/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusActualTailCuffAvoidance
public import Bolza.G4AnnulusActualTailFrontier
public import Bolza.G4AnnulusForestFlagCompression
import Bolza.CutMeshPlanarNormalRoundPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusActualForestPlacement

open Set
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
open CutMeshPlanarNormalAllChamberArcs
open CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalForestWindows CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusActualCuffReadout G4AnnulusActualForestBank G4AnnulusActualForestTail
open G4AnnulusForestSlotCoordinates

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}
variable {B : ActualBandCharts T removed}
variable {orders : ChamberOrders B.rect (fun i => (B.window i).positive)}
variable {capped : ChamberIndex
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i)))
    (fun i => (B.window i).width) → Bool}
variable {S : ChamberSourceDisk B.rect_rim orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk S g hm}

open CutMeshPlanarNormalEndpoint CutMeshPlanarNormalRoundPartition
open G4AnnulusActualTailCuffAvoidance G4AnnulusActualTailFrontier G4AnnulusForestFlagCompression
open G4AnnulusNormalizedRadialSide G4AnnulusSectorTreeCutRim

/-- The actual forest flag has the normalized image of its window end.
The two cases use the same original closed tail and transverse side. -/
theorem actualForestFlag_placement (D : DualTree T.mesh Finset.univ removed)
    (label : Fin (C.boundaryCount k) ↪ ChamberIndex
      (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
      (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i)))
      (fun i => (B.window i).width))
    (hcap : ∀ s, capped s = true ↔ s ∈ range label)
    (U : ∀ b, ActualPantsCuffRim N b (label b))
    (i : MeshBand T removed) (right side : Bool)
    (W : ForestSlot N i (bankBit B i right) (B.window i).levels) :
    ∃ u, sectorTreeCutRim T.cells B.disk S B.level (W.sector side) u =
        endPoint T.cells (bankSlot B i right, if side then 1 else 0) ∧
      radialSide N (W.sector side) u 0 = W.arc (if side then 1 else 0) := by
  have hpq (l : MeshBand T removed) :
      roundPoint (circleMidpoint T.cells B.disk B.rim (B.left l)) ≠
        roundPoint (circleMidpoint T.cells B.disk B.rim (B.right l)) := fun h =>
    (B.pairs l).1 (circle_midpoint_injective T.cells B.disk B.rim (roundPoint_injective h))
  let flag : RimEnd T.mesh removed := (bankSlot B i right, if side then 1 else 0)
  let tail := actualForestTail B i right side
  have hf := actualForestTail_on_sector_frontier D i right W side
  by_cases hj : capped (W.sector side).1 = true
  · obtain ⟨b, hb⟩ := (hcap _).mp hj
    let V : ActualPantsCuffRim N b (W.sector side).1 := hb ▸ U b
    have hcomp := V.compression (W.sector side).2
    have hgap := actualForestTrace_avoids_cuff_intervals D i right side W V
    exact forestFlag_capped_placement B.rim B.level B.disjoint hpq W side flag tail
      (actualForestTail_continuous B i right side) (actualForestTail_rim B i right side) hf
      (actualForestTail_corner B i right side) (actualForestTail_flag B i right side)
      V.left V.right V.lt hcomp hgap
  · have hfalse : capped (W.sector side).1 = false := by
      cases h : capped (W.sector side).1
      · rfl
      · exact (hj h).elim
    exact forestFlag_filled_placement B.rim B.level B.disjoint hpq W side flag tail
      (actualForestTail_continuous B i right side) (actualForestTail_rim B i right side) hf
      (actualForestTail_corner B i right side) (actualForestTail_flag B i right side) hfalse

end Bolza.G4AnnulusActualForestPlacement
