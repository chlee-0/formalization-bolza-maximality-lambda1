/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G4AnnulusActualCuffFrontierSlots
public import Bolza.G4AnnulusSectorCuffInterval
import Mathlib.Tactic.Choose

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusActualCuffTurn

open Set Metric Function Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCircleInterval
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalWholeCuffChambers CutMeshPlanarNormalChamberRunPasting
open CutMeshPlanarNormalChamberSectorOrder CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalSectorIntervals
open CutMeshPlanarNormalCuffAngularLength
open G4AnnulusActualCuffFrontierSlots G4AnnulusSectorTurn G4AnnulusSectorCuffInterval

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

variable {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}

/-- All slots of one labelled cuff use one cumulative angular map.
For each sector the compression is the restriction of that same map
to its affine angle chart, and it is injective on every original slot
placed in the sector. The closed-slot lift is the upstream chart input. -/
theorem exists_actual_cuff_sector_angles
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hr : ∀ i, 0 < r i) (s : ι → Bool)
    (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (c : Fin b) (hfront : roundCuff R E hE c ⊆ frontier (closure (strictChamber p q r s)))
    (O : ChamberSectorOrder (closure (strictChamber p q r s)) (chamberMiddleEnds F hr s))
    (chart : ∀ j, unitInterval ≃ₜ sectorInterval O.marks j)
    (hchart : ∀ j t, (chart j t).val = Path.segment
      (O.marks.cuts j.castSucc) (O.marks.cuts j.succ) t)
    (hread : ∀ z : unitInterval → ↥(frontier (closure (strictChamber p q r s))),
      Continuous z → Injective z →
      (∀ t, (z t).val ∉ chamberMiddleEnds F hr s) →
      ∃ (j : Fin (O.marks.length + 1)) (a : unitInterval → ↥(sectorInterval O.marks j)),
        Continuous a ∧ Injective a ∧
        (∀ t, (a t).val ∈ Ioo (O.marks.cuts j.castSucc) (O.marks.cuts j.succ)) ∧
        ∀ t, O.chart (circlePoint (a t).val) = z t) :
    let I := Fin ((M.cycle c).length + 1)
    ∃ (slot : I → RetainedSlot M removed) (j : I → Fin (O.marks.length + 1))
      (u : I → unitInterval → unitInterval) (a d : I → unitInterval) (had : ∀ i, a i < d i),
      let g := fun k => cuffAngle a d had ∘ sectorTurn O.marks k ∘ chart k
      (∀ k, Continuous (g k) ∧ Monotone (g k)) ∧
      ∀ i, slotLabel (slot i) = (M.cycle c).edge i ∧ Continuous (u i) ∧ Injective (g (j i) ∘ u i) ∧
        range (sectorTurn O.marks (j i) ∘ chart (j i) ∘ u i) = Icc (a i) (d i) ∧
        ∀ t, (O.chart (circlePoint (chart (j i) (u i t)).val)).val =
          roundSlot R E hE (slot i) (edgeInterval.symm t) := by
  classical
  let I := Fin ((M.cycle c).length + 1)
  obtain ⟨slot, z, hz⟩ := exists_actual_cuff_frontier_slots R D E hE c F hR hr s hfront
  have h (i : I) := hread (z i) (hz i).2.1 (hz i).2.2.1 (hz i).2.2.2.2
  choose j lift hlc hli _ hproj using h
  have hver (i : I) := closed_slot_in_sector_turn O.marks (j i) (chart (j i)) (lift i) (hlc i) (hli i)
  choose a d had hu _ hcoord hI using hver
  let u (i : I) := (chart (j i)).symm ∘ lift i
  let g (k : Fin (O.marks.length + 1)) := cuffAngle a d had ∘ sectorTurn O.marks k ∘ chart k
  refine ⟨slot, j, u, a, d, had, ?_, ?_⟩
  · intro k
    exact ⟨(cuffAngle_continuous a d had).comp
      ((sectorTurn_continuous O.marks k).comp (chart k).continuous),
      (cuffAngle_monotone a d had).comp (sectorTurn_affineChart_strictMono O.marks k
        (chart k) (hchart k)).monotone⟩
  · intro i
    have hsync : Injective (g (j i) ∘ u i) :=
      (cuff_angle_synchronized_on_slot O.marks (j i) (chart (j i)) (hchart (j i))
        a d had i (lift i) (hlc i) (hli i) (hI i)).2.2
    refine ⟨(hz i).1, hu i, hsync, ?_, ?_⟩
    · rw [show sectorTurn O.marks (j i) ∘ chart (j i) ∘ u i =
        sectorTurn O.marks (j i) ∘ lift i from funext fun t =>
          congrArg (sectorTurn O.marks (j i)) (hcoord i t)]
      exact hI i
    · intro t
      rw [show chart (j i) (u i t) = lift i t from hcoord i t, hproj i t]
      exact (hz i).2.2.2.1 t

end Bolza.G4AnnulusActualCuffTurn
