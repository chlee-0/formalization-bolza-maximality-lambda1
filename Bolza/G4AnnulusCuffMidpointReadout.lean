/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusCuffFlagReadout
public import Bolza.CutMeshPlanarNormalWholeCuffChambers
import all Bolza.CutMeshPlanarNormalDiskChambers

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusCuffMidpointReadout

open Set Metric Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open CutMeshPlanarNormalAllChamberArcs CutMeshPlanarNormalBoundaryEndCoordinates
open CutMeshPlanarNormalBridgeParameters CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChordLine CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalRim CutMeshPlanarNormalWholeCuffChambers
open G4AnnulusBandRimRetraction G4AnnulusCuffFlagReadout G4AnnulusSectorRimProjection
open G4AnnulusSectorRimUnique G4AnnulusSectorTurn

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}
variable {R : CellRealization K M} {E : TreeCut R removed ≃ₜ Disk}
variable {ι : Type} [Finite ι] {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hr : ∀ i, 0 < r i}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

/-- A retained slot outside the forest belongs to the unique original
occurrence of some cuff edge in the selected slot families. -/
theorem retained_nonforest_slot_in_cuff_family (D : DualTree M Finset.univ removed)
    (slot : ∀ c : Fin b, Fin ((M.cycle c).length + 1) → RetainedSlot M removed)
    (hslot : ∀ c i, slotLabel (slot c i) = (M.cycle c).edge i)
    (s : RetainedSlot M removed) (hs : slotLabel s ∉ forestEdges M removed) :
    ∃ c i, slot c i = s := by
  classical
  have hb : slotLabel s ∈ M.boundaryEdges := by
    by_contra hn
    exact hs (mem_forestEdges.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, s.property⟩, hn⟩)
  obtain ⟨c, i, he⟩ := (M.boundaryCover _).mp hb
  obtain ⟨t, _, ht⟩ := exists_unique_boundary_slot D hb
  exact ⟨c, i, (ht _ ((hslot c i).trans he)).trans (ht _ rfl).symm⟩

/-- The local cuff midpoint readout for the sector gap argument. A
projected cuff midpoint forces the actual sector and its original
midpoint parameter, and hence lies inside its cuff interval. -/
theorem sector_cuff_midpoint_readout
    (D : DualTree M Finset.univ removed)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (A : ChamberSourceDisk hR orders capped)
    (hlevel : ∀ i t u, chordSide (p i) (q i) (F i (t, u)).val = t.val)
    (label : Fin b ↪ ChamberIndex p q r)
    (hstrict : ∀ c, roundCuff R E hE c ⊆ strictChamber p q r (label c).val)
    (slot : ∀ c : Fin b, Fin ((M.cycle c).length + 1) → RetainedSlot M removed)
    (k : ∀ c : Fin b, Fin ((M.cycle c).length + 1) → Fin ((orders (label c)).marks.length + 1))
    (u : ∀ c : Fin b, Fin ((M.cycle c).length + 1) → unitInterval → unitInterval)
    (a d : ∀ c : Fin b, Fin ((M.cycle c).length + 1) → unitInterval)
    (hslot : ∀ c i, slotLabel (slot c i) = (M.cycle c).edge i)
    (hread : ∀ c i t, sectorFrontPoint A ⟨label c, k c i⟩ (u c i t) =
      roundSlot R E hE (slot c i) (edgeInterval.symm t))
    (hopen : ∀ c i, (sectorTurn (orders (label c)).marks (k c i) ∘ A.angleChart ⟨label c, k c i⟩)
        (u c i (edgeInterval midpoint)) ∈ Ioo (a c i) (d c i))
    (j : ChamberSector orders) (t : unitInterval)
    (s : RetainedSlot M removed) (hs : slotLabel s ∉ forestEdges M removed)
    (he : (bandRetraction F (A.attach.baseArc j t)).val = roundSlot R E hE s midpoint) :
    ∃ (c : Fin b) (i : Fin ((M.cycle c).length + 1)),
      j = ⟨label c, k c i⟩ ∧ slot c i = s ∧
        (sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j) t ∈ Ioo (a c i) (d c i) := by
  obtain ⟨c, i, hsi⟩ := retained_nonforest_slot_in_cuff_family D slot hslot s hs
  let z := roundSlot R E hE s midpoint
  have hz : z ∈ sphere (0 : ℂ) 1 := roundSlot_mem_sphere R E hE s _
  have hzstrict : z ∈ strictChamber p q r (label c).val :=
    hstrict c ⟨i, s, midpoint, hsi ▸ hslot c i, rfl⟩
  have hb (l : ι) : z ∉ closedBand (p l) (q l) (r l) := fun h =>
    (strictChamber_subset p q r (label c).val hzstrict).2 (mem_iUnion.mpr ⟨l, h⟩)
  have hfront : sectorFrontPoint A ⟨label c, k c i⟩ (u c i (edgeInterval midpoint)) = z := by
    rw [hread, edgeInterval.symm_apply_apply, hsi]
  obtain ⟨hj, ht⟩ := sector_retraction_unique_off_bands A hlevel hz hb he
    (sector_retraction_at_round_point A ⟨label c, k c i⟩ _ hz hfront)
  refine ⟨c, i, hj, hsi, ?_⟩
  rw [hj, ht]
  exact hopen c i

end Bolza.G4AnnulusCuffMidpointReadout
