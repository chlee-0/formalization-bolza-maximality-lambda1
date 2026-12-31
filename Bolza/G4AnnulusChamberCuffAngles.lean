/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusActualCuffTurn
public import Bolza.CutMeshPlanarNormalSectorSlotReadout

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusChamberCuffAngles

open Set Metric Function Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalAllChamberArcs
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalWholeCuffChambers
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalSectorSlotReadout
open G4AnnulusActualCuffTurn G4AnnulusSectorTurn

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
variable {F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i))}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {hr : ∀ i, 0 < r i}
variable {orders : ChamberOrders F hr} {capped : ChamberIndex p q r → Bool}

/-- The same sector charts that attach to the band disk read the
closed cuff slots and supply their normalized angular maps. -/
theorem exists_cuff_angles_on_chamber_chart
    (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (A : ChamberSourceDisk hR orders capped) (s : ChamberIndex p q r)
    (c : Fin b) (hfront : roundCuff R E hE c ⊆ frontier (closure (strictChamber p q r s.val))) :
    let I := Fin ((M.cycle c).length + 1)
    let O := orders s
    let chart := fun j : Fin (O.marks.length + 1) => A.angleChart ⟨s, j⟩
    ∃ (slot : I → RetainedSlot M removed) (j : I → Fin (O.marks.length + 1))
      (u : I → unitInterval → unitInterval) (a d : I → unitInterval) (had : ∀ i, a i < d i),
      let g := fun k => cuffAngle a d had ∘ sectorTurn O.marks k ∘ chart k
      (∀ k, Continuous (g k) ∧ Monotone (g k)) ∧
      ∀ i, slotLabel (slot i) = (M.cycle c).edge i ∧ Continuous (u i) ∧ Injective (g (j i) ∘ u i) ∧
        range (sectorTurn O.marks (j i) ∘ chart (j i) ∘ u i) = Icc (a i) (d i) ∧
        ∀ t, (O.chart (circlePoint (chart (j i) (u i t)).val)).val =
          roundSlot R E hE (slot i) (edgeInterval.symm t) :=
  exists_actual_cuff_sector_angles F hR hr s.val R D E hE c hfront (orders s)
    (fun j => A.angleChart ⟨s, j⟩) (fun j => A.angleChart_val ⟨s, j⟩)
    (exists_closed_slot_in_sector (orders s))

end Bolza.G4AnnulusChamberCuffAngles
