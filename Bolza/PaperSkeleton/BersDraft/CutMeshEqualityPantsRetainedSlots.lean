/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsActualSource
public import Bolza.CutMeshPlanarNormalCuffIndex
import Bolza.CutMeshPlanarNormalBoundaryEndCoordinates
import all Bolza.CutMeshPlanarNormalPairMidpoints

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRetainedSlots

open Function Model Geodesics
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs
open CutMeshSideData CutMeshDualTree CutMeshIncidenceCounts CutMeshEqualityPantsForest
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalBoundaryEndCoordinates
open CutMeshPlanarNormalCuffIndex CutMeshPlanarNormalPairMidpoints
open CutMeshEqualityPantsActualSource

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}
variable {T : SideMeshData C k K} {removed : Finset (Fin T.e)}

abbrev RetainedSlotIndex (T : SideMeshData C k K) (removed : Finset (Fin T.e)) :=
  (MeshBand T removed × Bool) ⊕ BoundaryIndex T.mesh

/-- False is the rectangle half at depth zero on side zero.
The rectangle can place the chosen left slot on either side. -/
def actualForestSlot (B : ActualBandCharts T removed) (i : MeshBand T removed) (bit : Bool) :
    RetainedSlot T.mesh removed := by
  classical
  exact if B.leftSide i = 0 then
    (if bit then B.right i else B.left i)
  else
    (if bit then B.left i else B.right i)

theorem actualForestSlot_pair (B : ActualBandCharts T removed) (i : MeshBand T removed) :
    actualForestSlot B i false ≠ actualForestSlot B i true ∧
    slotLabel (actualForestSlot B i false) = i.val ∧ slotLabel (actualForestSlot B i true) = i.val := by
  classical
  by_cases h : B.leftSide i = 0
  · simpa [actualForestSlot, h] using B.pairs i
  · have hs : B.right i ≠ B.left i ∧ slotLabel (B.right i) = i.val ∧ slotLabel (B.left i) = i.val :=
      ⟨(B.pairs i).1.symm, (B.pairs i).2.2, (B.pairs i).2.1⟩
    simpa [actualForestSlot, h] using hs

theorem actualForestSlot_label (B : ActualBandCharts T removed) (i : MeshBand T removed) (bit : Bool) :
    slotLabel (actualForestSlot B i bit) = i.val := by
  cases bit
  · exact (actualForestSlot_pair B i).2.1
  · exact (actualForestSlot_pair B i).2.2

def slotIndexMap (B : ActualBandCharts T removed)
    (cuff : BoundaryIndex T.mesh → RetainedSlot T.mesh removed) :
    RetainedSlotIndex T removed → RetainedSlot T.mesh removed :=
  Sum.elim (fun i => actualForestSlot B i.1 i.2) cuff

theorem slotIndex_injective (B : ActualBandCharts T removed)
    (cuff : BoundaryIndex T.mesh → RetainedSlot T.mesh removed)
    (hc : ∀ j, slotLabel (cuff j) = cuffIndexEdge T.mesh j) :
    Injective (slotIndexMap B cuff) := by
  have mixed (i : MeshBand T removed × Bool) (j : BoundaryIndex T.mesh) :
      actualForestSlot B i.1 i.2 ≠ cuff j := by
    intro he
    have h := congrArg slotLabel he
    rw [actualForestSlot_label, hc] at h
    exact (mem_forestEdges.mp i.1.property).2 (h.symm ▸ cuffIndexEdge_mem T.mesh j)
  rintro (⟨i, b⟩ | j) (⟨l, d⟩ | w) h
  · have he : actualForestSlot B i b = actualForestSlot B l d := h
    have hi := congrArg slotLabel he
    rw [actualForestSlot_label, actualForestSlot_label] at hi
    have hil : i = l := Subtype.ext hi
    subst l
    cases b <;> cases d
    · rfl
    · exact ((actualForestSlot_pair B i).1 he).elim
    · exact ((actualForestSlot_pair B i).1 he.symm).elim
    · rfl
  · exact (mixed (i, b) w h).elim
  · exact (mixed (l, d) j h.symm).elim
  · have he : cuff j = cuff w := h
    exact congrArg Sum.inr (cuffIndexEdge_injective T.mesh
      ((hc j).symm.trans ((congrArg slotLabel he).trans (hc w))))

theorem slotIndex_surjective (D : DualTree T.mesh Finset.univ removed)
    (B : ActualBandCharts T removed) (cuff : BoundaryIndex T.mesh → RetainedSlot T.mesh removed)
    (hc : ∀ j, slotLabel (cuff j) = cuffIndexEdge T.mesh j) :
    Surjective (slotIndexMap B cuff) := by
  intro a
  by_cases ha : slotLabel a ∈ T.mesh.boundaryEdges
  · obtain ⟨i, j, hj⟩ := (T.mesh.boundaryCover _).mp ha
    let w : BoundaryIndex T.mesh := ⟨i, j⟩
    obtain ⟨s, _, hs⟩ := exists_unique_boundary_slot D ha
    exact ⟨Sum.inr w, (hs (cuff w) ((hc w).trans hj)).trans (hs a rfl).symm⟩
  · have hforest : slotLabel a ∈ forestEdges T.mesh removed := mem_forestEdges.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, a.property⟩, ha⟩
    let i : MeshBand T removed := ⟨slotLabel a, hforest⟩
    obtain ⟨hne, hl, hr⟩ := actualForestSlot_pair B i
    rcases pair_slot_cases (r := a) hne (hl.trans hr.symm) (hl.symm ▸ i.property) hl.symm with h | h
    · exact ⟨Sum.inl (i, false), Subtype.ext h.symm⟩
    · exact ⟨Sum.inl (i, true), Subtype.ext h.symm⟩

/-- The two slots of each forest band and the slots of each cuff
enumerate the retained sides of the original tree cut exactly once. -/
def retainedSlotEquiv (D : DualTree T.mesh Finset.univ removed)
    (B : ActualBandCharts T removed) (cuff : BoundaryIndex T.mesh → RetainedSlot T.mesh removed)
    (hc : ∀ j, slotLabel (cuff j) = cuffIndexEdge T.mesh j) :
    RetainedSlotIndex T removed ≃ RetainedSlot T.mesh removed :=
  Equiv.ofBijective (slotIndexMap B cuff)
    ⟨slotIndex_injective B cuff hc, slotIndex_surjective D B cuff hc⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRetainedSlots
