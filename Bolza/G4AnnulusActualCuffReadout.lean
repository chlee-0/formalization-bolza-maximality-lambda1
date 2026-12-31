/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
public import Bolza.G4AnnulusCuffFlagReadout
import Bolza.CutMeshPlanarNormalRimSlotCover
import all Bolza.CutMeshPlanarNormalActualChamberRim
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaCuffIntervalEnds

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusActualCuffReadout

open Set Metric Topology Function
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (leftPoint)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk (cutSide)
open PaperSkeleton.BersDraft.HighSystoleGeometryBetaCuffIntervalEnds
open CutMeshPlanarNormalActualChamberRim CutMeshPlanarNormalAllChamberArcs
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalForestWindows CutMeshPlanarNormalMarkedCircle
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalRimSlotCover
open G4AnnulusCuffFlagReadout G4AnnulusSectorRimProjection G4AnnulusSectorRimUnique
open G4AnnulusSectorTurn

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
variable {b : Fin (C.boundaryCount k)} {s : ChamberIndex
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i)))
    (fun i => (B.window i).width)}

theorem nonforest_roundSlot_off_bands (slot : RetainedSlot T.mesh removed)
    (hs : slotLabel slot ∉ forestEdges T.mesh removed)
    (t : unitInterval) (i : MeshBand T removed) :
    roundSlot T.cells B.disk B.rim slot (edgeInterval.symm t) ∉ closedBand
      (roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
      (roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i))) (B.window i).width :=
  roundSlot_avoids_other_band T.cells B.disk B.rim (B.left i) (B.right i) (B.window i)
    (fun h => hs (((congrArg slotLabel h).trans (B.pairs i).2.1).symm ▸ i.property))
    (fun h => hs (((congrArg slotLabel h).trans (B.pairs i).2.2).symm ▸ i.property)) _

theorem actualCuff_slot_nonforest (U : ActualPantsCuffRim N b s) (a : Fin ((T.mesh.cycle b).length + 1)) :
    slotLabel (U.slot a) ∉ forestEdges T.mesh removed := by
  rw [U.slot_label]
  intro h
  exact (mem_forestEdges.mp h).2 ((T.mesh.boundaryCover _).mpr ⟨b, a, rfl⟩)

theorem actualCuff_param_regular (D : DualTree T.mesh Finset.univ removed)
    (U : ActualPantsCuffRim N b s) (a : Fin ((T.mesh.cycle b).length + 1)) :
    Continuous (U.param a) ∧ Injective (U.param a) := by
  let j : ChamberSector orders := ⟨s, U.sector a⟩
  let z (t : unitInterval) := roundSlot T.cells B.disk B.rim (U.slot a) (edgeInterval.symm t)
  have hz (t : unitInterval) : z t ∈ sphere (0 : ℂ) 1 :=
    roundSlot_mem_sphere T.cells B.disk B.rim (U.slot a) _
  have hc : Continuous z :=
    (roundSlot_continuous T.cells B.disk B.rim (U.slot a)).comp edgeInterval.symm.continuous
  letI cuffBandT2 : T2Space (BandAttachment B.rect) := S.bandChart.isEmbedding.t2Space
  have hEmb := ((S.attach.base_continuous j).isClosedEmbedding (S.attach.base_injective j)).isEmbedding
  have hcompose : Continuous (S.attach.baseArc j ∘ U.param a) := by
    have he : S.attach.baseArc j ∘ U.param a =
        fun t => leftPoint _ _ ⟨z t, sphere_subset_closedBall (hz t)⟩ :=
      funext fun t => sector_lift_at_round_point S j (U.param a t) (hz t) (U.outside a t)
    rw [he]
    exact continuous_quot_mk.comp (continuous_inl.comp (hc.subtype_mk _))
  refine ⟨hEmb.continuous_iff.mpr hcompose, ?_⟩
  intro t w h
  apply edgeInterval.symm.injective
  apply (cutSide_closedEmbedding T.cells D (U.slot a).val).injective
  apply roundSlot_eq_cutSide T.cells B.disk B.rim (U.slot a) (U.slot a)
  exact (U.outside a t).symm.trans ((congrArg (sectorFrontPoint S j) h).trans (U.outside a w))

/-- A strictly interior cuff angle comes from an open parameter of
its original retained slot. -/
theorem actualCuff_open_angle_parameter (D : DualTree T.mesh Finset.univ removed)
    (U : ActualPantsCuffRim N b s) (a : Fin ((T.mesh.cycle b).length + 1))
    {y : unitInterval} (hy : y ∈ Ioo (U.left a) (U.right a)) :
    ∃ t : unitInterval, t ≠ 0 ∧ t ≠ 1 ∧
      (sectorTurn (orders s).marks (U.sector a) ∘ S.angleChart ⟨s, U.sector a⟩ ∘ U.param a) t = y := by
  let j : ChamberSector orders := ⟨s, U.sector a⟩
  let f := sectorTurn (orders s).marks (U.sector a) ∘ S.angleChart j ∘ U.param a
  have hu := actualCuff_param_regular D U a
  have hc : Continuous f := (sectorTurn_continuous (orders s).marks (U.sector a)).comp
    ((S.angleChart j).continuous.comp hu.1)
  have hi : Injective f := (sectorTurn_strictMono (orders s).marks (U.sector a)).injective.comp
    ((S.angleChart j).injective.comp hu.2)
  have hI : range f = Icc (U.left a) (U.right a) := U.angle_range a
  have hmem : y ∈ range f := by
    rw [hI]
    exact ⟨hy.1.le, hy.2.le⟩
  obtain ⟨t, ht⟩ := hmem
  refine ⟨t, ?_, ?_, ht⟩
  · rintro rfl
    rcases cuff_interval_end_values f hc hi hI with h | h
    · exact hy.1.ne (ht.symm.trans h.1).symm
    · exact hy.2.ne (ht.symm.trans h.2)
  · rintro rfl
    rcases cuff_interval_end_values f hc hi hI with h | h
    · exact hy.2.ne (ht.symm.trans h.2)
    · exact hy.1.ne (ht.symm.trans h.1).symm

end Bolza.G4AnnulusActualCuffReadout
