/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusActualForestTail
public import Bolza.G4AnnulusActualCuffReadout
import all Bolza.CutMeshPlanarNormalActualChamberRim

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusActualTailCuffAvoidance

open Set Metric Function Topology
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (leftPoint rightPoint)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalActualChamberRim CutMeshPlanarNormalAllChamberArcs
open CutMeshPlanarNormalBandDepth CutMeshPlanarNormalBandSourceDisk CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCircleChords CutMeshPlanarNormalForestWindows CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusActualCuffReadout G4AnnulusActualForestBank G4AnnulusActualForestTail
open G4AnnulusActualTailParameter G4AnnulusBandRimRetraction G4AnnulusForestSlotCoordinates
open G4AnnulusSectorRimProjection G4AnnulusSectorRimUnique G4AnnulusSectorTurn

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

private theorem cuff_open_round_ne_tail
    (i : MeshBand T removed) (right side : Bool) (t : unitInterval)
    {slot : RetainedSlot T.mesh removed} (hne : slotLabel slot ≠ i.val)
    {v : unitInterval} (h₀ : v ≠ 0) (h₁ : v ≠ 1) :
    roundSlot T.cells B.disk B.rim slot (edgeInterval.symm v) ≠ (actualForestTail B i right side t).val := by
  let u := (bankMap B i right).symm (tailParameter side t)
  intro he
  have hc := roundSlot_eq_cutSide T.cells B.disk B.rim slot (bankSlot B i right)
    (edgeInterval.symm v) (edgeInterval.symm u) he
  have hs : slot = bankSlot B i right := Subtype.ext (cutSide_open_disjoint T.cells slot.property h₀ h₁ _ hc)
  exact hne ((congrArg slotLabel hs).trans (bankSlot_label B i right))

/-- On the capped chamber, the trace from its forest corner to the
original flag avoids every open cuff interval of the common turn. -/
theorem actualForestTrace_avoids_cuff_intervals (D : DualTree T.mesh Finset.univ removed)
    (i : MeshBand T removed) (right side : Bool)
    (W : ForestSlot N i (bankBit B i right) (B.window i).levels)
    {b : Fin (C.boundaryCount k)} (U : ActualPantsCuffRim N b (W.sector side).1)
    (w : unitInterval)
    (htrace : (∃ t, S.attach.baseArc (W.sector side) w =
        leftPoint _ _ (actualForestTail B i right side t)) ∨
      ∃ t, S.attach.baseArc (W.sector side) w = rightPoint _ _
        ⟨i, bankBit B i right, (B.window i).levels.symm (tailCorner side), t⟩)
    (a : Fin ((T.mesh.cycle b).length + 1)) :
    (sectorTurn (orders (W.sector side).1).marks (W.sector side).2 ∘ S.angleChart (W.sector side)) w ∉
      Ioo (U.left a) (U.right a) := by
  let j := W.sector side
  let j' : ChamberSector orders := ⟨j.1, U.sector a⟩
  let O := (orders j.1).marks
  let θ := sectorTurn O j.2 ∘ S.angleChart j
  intro h
  obtain ⟨v, hv₀, hv₁, hv⟩ := actualCuff_open_angle_parameter D U a (y := θ w) h
  let z := roundSlot T.cells B.disk B.rim (U.slot a) (edgeInterval.symm v)
  have hsv : z ∈ sphere (0 : ℂ) 1 := roundSlot_mem_sphere T.cells B.disk B.rim (U.slot a) _
  have he : sectorFrontPoint S j w = z := by
    have hθ : sectorTurn O j'.2 (S.angleChart j' (U.param a v)) =
        sectorTurn O j.2 (S.angleChart j w) := hv
    have harg : circlePoint (S.angleChart j' (U.param a v)).val =
        circlePoint (S.angleChart j w).val :=
      (circlePoint_sectorTurn O j'.2 (S.angleChart j' (U.param a v))).symm.trans
        ((congrArg (fun t : unitInterval => circlePoint (O.start + t.val)) hθ).trans
          (circlePoint_sectorTurn O j.2 (S.angleChart j w)))
    change ((orders j.1).chart (circlePoint (S.angleChart j w).val)).val = z
    rw [← harg]
    exact U.outside a v
  have hret := sector_retraction_at_round_point S j w hsv he
  have hn := actualCuff_slot_nonforest U a
  rcases htrace with ⟨t, ht⟩ | ⟨t, ht⟩
  · change S.attach.baseArc j w = leftPoint _ _ (actualForestTail B i right side t) at ht
    rw [ht, bandRetraction_left] at hret
    exact cuff_open_round_ne_tail i right side t (fun hh => hn (hh.symm ▸ i.property)) hv₀ hv₁ hret.symm
  · change S.attach.baseArc j w = rightPoint _ _
      ⟨i, bankBit B i right, (B.window i).levels.symm (tailCorner side), t⟩ at ht
    rw [ht, bandRetraction_right] at hret
    have hz : z ∈ CutMeshPlanarNormalDiskChambers.closedBand
        (roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
        (roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i))) (B.window i).width := by
      rw [← hret]
      change (B.rect i ((B.window i).levels.symm (tailCorner side), bandDepth (bankBit B i right) 0)).val ∈ _
      exact (B.rect i _).property
    exact nonforest_roundSlot_off_bands (U.slot a) hn v i hz

end Bolza.G4AnnulusActualTailCuffAvoidance
