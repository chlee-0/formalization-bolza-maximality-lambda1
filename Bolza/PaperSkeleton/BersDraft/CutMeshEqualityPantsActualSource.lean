/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalActualRimSync
public import Bolza.CutMeshPlanarNormalBandSideLabels
public import Bolza.CutMeshPlanarNormalActualChamberSourceDisk
public import Bolza.G4AnnulusForestSlotCoordinates
public import Bolza.G4AnnulusNormalizedCuffSlots
import Bolza.PaperSkeleton.BersDraft.CutMeshSideAdapter
import Bolza.CutMeshPlanarNormalRoundPartition
import Mathlib.Tactic.Choose
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource

open Set Metric Topology Model Geodesics
open ThinPartFermi (Plane)
open CutMeshCellRealization CutMeshDualTree CutMeshEqualityPantsArcAttachment
open CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsForest
open CutMeshSideAdapter CutMeshSideData
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCoreEuler CutTopologyCWInputs
open CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalActualChamberSourceDisk CutMeshPlanarNormalActualRimSync
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBandSideLabels CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalCircleChords CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRim
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalWholeCuffChambers
open CutMeshPlanarNormalRoundPartition CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalCuffAngularLength
open G4AnnulusForestSlotCoordinates G4AnnulusNormalizedCuffSlots G4AnnulusNormalizedRadialSide
open G4AnnulusSectorTurn

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

abbrev MeshBand (T : SideMeshData C k K) (removed : Finset (Fin T.e)) :=
  {i : Fin T.e // i ∈ forestEdges T.mesh removed}

/-- All band charts use the chosen original tree cut and its retained
slot labels. Each rectangle records which outside side reads each slot. -/
structure ActualBandCharts (T : SideMeshData C k K) (removed : Finset (Fin T.e)) where
  disk : TreeCut T.cells removed ≃ₜ Disk
  rim : ∀ x, (disk x).val ∈ sphere (0 : Plane) 1 ↔ x ∈ retainedRim T.cells removed
  left : MeshBand T removed → RetainedSlot T.mesh removed
  right : MeshBand T removed → RetainedSlot T.mesh removed
  width : MeshBand T removed → ℝ
  window : ∀ i, BandWindowMatch T.cells disk rim (left i) (right i) (width i)
  pairs : ∀ i, left i ≠ right i ∧ slotLabel (left i) = i.val ∧ slotLabel (right i) = i.val
  disjoint : Pairwise fun i j =>
    let m := roundPoint ∘ circleMidpoint T.cells disk rim
    Disjoint (closedBand (m (left i)) (m (right i)) (window i).width)
      (closedBand (m (left j)) (m (right j)) (window j).width)
  rect : ∀ i,
    let m := roundPoint ∘ circleMidpoint T.cells disk rim
    (LevelInterval (window i).width × unitInterval) ≃ₜ
      ↥(closedBand (m (left i)) (m (right i)) (window i).width)
  level : ∀ i t u,
    let m := roundPoint ∘ circleMidpoint T.cells disk rim
    chordSide (m (left i)) (m (right i)) (rect i (t, u)).val = t.val
  rect_rim : ∀ i t u, (rect i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1
  leftSide : MeshBand T removed → unitInterval
  rightSide : MeshBand T removed → unitInterval
  sides : ∀ i, (leftSide i = 0 ∨ leftSide i = 1) ∧ (rightSide i = 0 ∨ rightSide i = 1) ∧
    leftSide i ≠ rightSide i
  outside : ∀ i t,
    (rect i (t, leftSide i)).val = roundSlot T.cells disk rim (left i) (edgeInterval.symm ((window i).leftParam t)) ∧
    (rect i (t, rightSide i)).val = roundSlot T.cells disk rim (right i) (edgeInterval.symm ((window i).rightParam t))

theorem exists_actual_band_charts (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (hχ : eulerCount K.complex = -1) (hb : C.boundaryCount k = 3) :
    Nonempty (ActualBandCharts T removed) := by
  obtain ⟨E, hE, p, q, r, B, _, _, hpair, _, _, _, _, hd⟩ :=
    exists_synchronized_forest_rim T D hχ hb
  have hex (i : MeshBand T removed) := exists_slot_labelled_band_rectangle T.cells E hE (p i) (q i) (B i)
  choose F hF u w hu hw huw htrace using hex
  exact ⟨⟨E, hE, p, q, r, B, hpair, hd, F, fun i t z => (hF i t z).1, fun i t z => (hF i t z).2,
    u, w, fun i => ⟨hu i, hw i, huw i⟩, htrace⟩⟩

/-- Specialize the checked sector attachment to the actual equality
mesh, with its own marked rectangles and three cuff chambers. -/
theorem exists_actual_three_cuff_source (T : SideMeshData C k K)
    {removed : Finset (Fin T.e)} (D : DualTree T.mesh Finset.univ removed)
    (hχ : eulerCount K.complex = -1) (hb : C.boundaryCount k = 3)
    (B : ActualBandCharts T removed) :
    let m := roundPoint ∘ circleMidpoint T.cells B.disk B.rim
    let p := m ∘ B.left
    let q := m ∘ B.right
    let r := fun i => (B.window i).width
    ∃ (label : Fin (C.boundaryCount k) ↪ ChamberIndex p q r)
      (orders : ChamberOrders B.rect (fun i => (B.window i).positive))
      (capped : ChamberIndex p q r → Bool),
      (∀ i, roundCuff T.cells B.disk B.rim i ⊆ frontier (closure (strictChamber p q r (label i).val))) ∧
      (∀ s, capped s = true ↔ s ∈ range label) ∧
      Nonempty (ChamberSourceDisk B.rect_rim orders capped) := by
  have hEuler : (T.v : ℤ) - (T.e : ℤ) + (T.f : ℤ) + (C.boundaryCount k : ℤ) = 2 := by
    rw [← sideEuler_eq T, hχ, hb] <;> rfl
  have hcount : 1 < C.boundaryCount k := by rw [hb] <;> norm_num
  exact exists_actual_chamberSource_disk T.cells D hEuler hcount B.disk B.rim B.left B.right
    B.pairs B.width B.window B.disjoint B.rect (fun i t u => ⟨B.level i t u, B.rect_rim i t u⟩)

variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}
variable {B : ActualBandCharts T removed}
variable {orders : ChamberOrders B.rect (fun i => (B.window i).positive)}
variable {capped : ChamberIndex
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left i)))
    (fun i => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right i)))
    (fun i => (B.window i).width) → Bool}
variable {S : ChamberSourceDisk B.rect_rim orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- Closed cuff arcs and the synchronized angular chart on the same
normalized source used for the selected actual mesh. -/
structure ActualPantsCuffRim (N : NormalizedChamberDisk S g hm)
    (i : Fin (C.boundaryCount k)) (s : ChamberIndex
      (fun l => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left l)))
      (fun l => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right l)))
      (fun l => (B.window l).width)) where
  slot : Fin ((T.mesh.cycle i).length + 1) → RetainedSlot T.mesh removed
  sector : Fin ((T.mesh.cycle i).length + 1) → Fin ((orders s).marks.length + 1)
  param : Fin ((T.mesh.cycle i).length + 1) → unitInterval → unitInterval
  left : Fin ((T.mesh.cycle i).length + 1) → unitInterval
  right : Fin ((T.mesh.cycle i).length + 1) → unitInterval
  lt : ∀ j, left j < right j
  compression : ∀ j, g ⟨s, j⟩ = cuffAngle left right lt ∘ sectorTurn (orders s).marks j ∘ S.angleChart ⟨s, j⟩
  slot_label : ∀ j, slotLabel (slot j) = (T.mesh.cycle i).edge j
  angle_range : ∀ j, range (sectorTurn (orders s).marks (sector j) ∘ S.angleChart ⟨s, sector j⟩ ∘ param j) =
    Icc (left j) (right j)
  outside : ∀ j t, ((orders s).chart (circlePoint (S.angleChart ⟨s, sector j⟩ (param j t)).val)).val =
    roundSlot T.cells B.disk B.rim (slot j) (edgeInterval.symm t)
  embedded : ∀ j, IsClosedEmbedding (fun t => radialSide N ⟨s, sector j⟩ (param j t) 0)
  on_rim : ∀ j t, (N.disk (radialSide N ⟨s, sector j⟩ (param j t) 0)).val ∈ sphere (0 : Plane) 1

/-- Both the cuff arcs and the full paired forest arcs live on one
normalized disk of the actual mesh. -/
theorem exists_actual_normalized_rim_arcs (D : DualTree T.mesh Finset.univ removed)
    (S : ChamberSourceDisk B.rect_rim orders capped)
    (label : Fin (C.boundaryCount k) ↪ ChamberIndex
      (fun l => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left l)))
      (fun l => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right l)))
      (fun l => (B.window l).width))
    (hfront : ∀ i, roundCuff T.cells B.disk B.rim i ⊆
      frontier (closure (strictChamber
        (fun l => roundPoint (circleMidpoint T.cells B.disk B.rim (B.left l)))
        (fun l => roundPoint (circleMidpoint T.cells B.disk B.rim (B.right l)))
        (fun l => (B.window l).width) (label i).val)))
    (hcap : ∀ i, capped (label i) = true) :
    ∃ (g : ChamberSector orders → unitInterval → unitInterval) (_ : ∀ j, Continuous (g j))
      (hm : ∀ j, Monotone (g j)) (N : NormalizedChamberDisk S g hm),
      (∀ i, Nonempty (ActualPantsCuffRim N i (label i))) ∧
      ∀ i bit, Nonempty (ForestSlot N i bit (B.window i).levels) := by
  obtain ⟨g, hg, hm, N, hslots⟩ := exists_normalized_cuff_slots T.cells D B.disk B.rim S label hfront hcap
  refine ⟨g, hg, hm, N, ?_, ?_⟩
  · intro i
    obtain ⟨slot, sector, u, a, d, had, hcomp, hs⟩ := hslots i
    exact ⟨⟨slot, sector, u, a, d, had, hcomp, fun j => (hs j).1,
      fun j => (hs j).2.1, fun j => (hs j).2.2.1, fun j => (hs j).2.2.2.1,
      fun j => (hs j).2.2.2.2⟩⟩
  · intro i bit
    exact exists_forestSlot N B.level B.disjoint
      (fun l he => (B.pairs l).1 (circle_midpoint_injective T.cells B.disk B.rim (roundPoint_injective he)))
      hg i bit (B.window i).levels

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
