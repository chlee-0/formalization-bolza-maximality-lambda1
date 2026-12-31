/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalWholeCuffChambers
public import Bolza.CutMeshPlanarNormalChamberSectorOrder
import all Bolza.CutMeshPlanarNormalActualChamberRim
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.G4AnnulusActualCuffFrontierSlots

open Set Metric Function Topology
open ThinPartFermi (Plane)
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshDualTree PaperSkeleton.BersDraft.CutMeshEqualityPantsForest
open PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment (Disk)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsTreeMarks
open CutMeshPlanarNormalRim CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalWholeCuffChambers CutMeshPlanarNormalActualChamberRim
open CutMeshPlanarNormalBoundaryEndCoordinates
open CutMeshPlanarNormalChamberRunPasting CutMeshPlanarNormalBandHalfPatches
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- Read each original, closed cuff slot on the selected chamber's
frontier. All of its points, including the original endpoint flags,
miss the middle seam marks of the sector order. -/
theorem exists_actual_cuff_frontier_slots
    (R : CellRealization K M) (D : DualTree M Finset.univ removed)
    (E : TreeCut R removed ≃ₜ Disk)
    (hE : ∀ z : TreeCut R removed, (E z).val ∈ sphere (0 : Plane) 1 ↔ z ∈ retainedRim R removed)
    (c : Fin b) {ι : Type} {p q : ι → ℂ} {r : ι → ℝ}
    (F : ∀ i, (LevelInterval (r i) × unitInterval) ≃ₜ ↥(closedBand (p i) (q i) (r i)))
    (hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)
    (hr : ∀ i, 0 < r i) (s : ι → Bool)
    (hfront : roundCuff R E hE c ⊆ frontier (closure (strictChamber p q r s))) :
    let I := Fin ((M.cycle c).length + 1)
    ∃ (slot : I → RetainedSlot M removed)
      (a : I → unitInterval → ↥(frontier (closure (strictChamber p q r s)))),
      ∀ j, slotLabel (slot j) = (M.cycle c).edge j ∧ Continuous (a j) ∧ Injective (a j) ∧
        (∀ t, (a j t).val = roundSlot R E hE (slot j) (edgeInterval.symm t)) ∧
        ∀ t, (a j t).val ∉ chamberMiddleEnds F hr s := by
  classical
  let I := Fin ((M.cycle c).length + 1)
  have hex (j : I) : ∃ slot : RetainedSlot M removed, slotLabel slot = (M.cycle c).edge j := by
    obtain ⟨slot, hs, _⟩ := exists_unique_boundary_slot D
      ((M.boundaryCover ((M.cycle c).edge j)).mpr ⟨c, j, rfl⟩)
    exact ⟨slot, hs⟩
  let slot (j : I) := Classical.choose (hex j)
  have hslot (j : I) : slotLabel (slot j) = (M.cycle c).edge j := Classical.choose_spec (hex j)
  let a (j : I) (t : unitInterval) : ↥(frontier (closure (strictChamber p q r s))) :=
    ⟨roundSlot R E hE (slot j) (edgeInterval.symm t),
      hfront ⟨j, slot j, edgeInterval.symm t, hslot j, rfl⟩⟩
  refine ⟨slot, a, fun j => ⟨hslot j, ?_, ?_, fun _ => rfl, ?_⟩⟩
  · exact ((roundSlot_continuous R E hE (slot j)).comp edgeInterval.symm.continuous).subtype_mk _
  · intro t u he
    apply edgeInterval.symm.injective
    apply (cutSide_closedEmbedding R D (slot j).val).injective
    have hround : roundSlot R E hE (slot j) (edgeInterval.symm t) =
        roundSlot R E hE (slot j) (edgeInterval.symm u) :=
      congrArg (fun z : ↥(frontier (closure (strictChamber p q r s))) => z.val) he
    exact roundSlot_eq_cutSide R E hE (slot j) (slot j) _ _ hround
  · rintro t ⟨i, hi⟩
    have hsphere : (a j t).val ∈ sphere (0 : ℂ) 1 :=
      roundSlot_mem_sphere R E hE (slot j) _
    change (F i (extremeLevel (hr i) (s i), bandMiddle)).val = (a j t).val at hi
    rcases (hR i _ bandMiddle).mp (hi.symm ▸ hsphere) with h | h
    · have he := congrArg (fun u : unitInterval => u.val) h
      change (1 / 2 : ℝ) = 0 at he
      norm_num at he
    · have he := congrArg (fun u : unitInterval => u.val) h
      change (1 / 2 : ℝ) = 1 at he
      norm_num at he

end Bolza.G4AnnulusActualCuffFrontierSlots
