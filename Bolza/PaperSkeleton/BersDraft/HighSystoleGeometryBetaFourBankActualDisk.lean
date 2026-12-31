/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.G5FourBankCuffGap.Coordinates
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankGapCover
public import Bolza.CutMeshPlanarNormalActualChamberSourceDisk
import Bolza.CutMeshPlanarNormalRoundPartition
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualDisk

open Set Metric Model Geodesics
open CutMeshDualTree TorusTwoHoledCutMeshCore
open TorusTwoHoledCutPieces (boundaryCount)
open CutMeshPlanarNormalActualSectorOrder CutMeshPlanarNormalAllChamberArcs
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalChamberSourceAssembly CutMeshPlanarNormalCircleChords
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalLevelWindow
open CutMeshPlanarNormalMarkedCircle CutMeshPlanarNormalRoundPartition
open CutMeshPlanarNormalWholeCuffChambers
open HighSystoleGeometryBetaFourBankChambers HighSystoleGeometryBetaFourBankEuler
open HighSystoleGeometryBetaFourBankGapCover HighSystoleGeometryBetaFourBankTargetOverlap
open HighSystoleGeometryBetaFourBankTailCoordinates (bandSet bandScore)
open Bolza.G5FourBankCuffGap.Coordinates (bandLeft bandRight)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

abbrev FourBankChamberIndex (B : FourBankChambers T removed) :=
  ChamberIndex (bandLeft B) (bandRight B) (fun i => (B.window i).width)

abbrev FourBankRectangles (B : FourBankChambers T removed) :=
  ∀ i : ForestLabel T removed, (LevelInterval (B.window i).width × unitInterval) ≃ₜ ↥(bandSet B i)

abbrev FourBankChamberOrders (B : FourBankChambers T removed) (F : FourBankRectangles B) :=
  ChamberOrders F (fun i => (B.window i).positive)

/-- The actual cap labels, including proof that each chamber is live. -/
def fourBankChamberLabel (B : FourBankChambers T removed) :
    Fin (boundaryCount D.incident k) ↪ FourBankChamberIndex B where
  toFun i := ⟨B.chamber i, labelled_chamber_nonempty B i⟩
  inj' := fun _ _ e => B.chamber.injective (congrArg Subtype.val e)

theorem four_bank_cuff_frontier (B : FourBankChambers T removed)
    (i : Fin (boundaryCount D.incident k)) :
    roundCuff T.cells B.disk B.rim i ⊆ frontier (chamberClosure B (B.chamber i)) := by
  intro z hz
  have h := (B.capProperties i).2.2.2.2.2.2 (mem_image_of_mem _ hz)
  rw [← (B.capProperties i).2.2.2.2.2.1] at h
  obtain ⟨y, hy, e⟩ := h
  exact (B.shrink i).injective e ▸ hy

theorem four_bank_band_midpoints_ne (B : FourBankChambers T removed) (i : ForestLabel T removed) :
    bandLeft B i ≠ bandRight B i := fun h => (B.pairSlots i).1
      (circle_midpoint_injective T.cells B.disk B.rim (roundPoint_injective h))

/-- Use the same actual band rectangles and chamber signs as the cap
construction to select the common sector attachment. -/
theorem exists_four_bank_actual_disk (B : FourBankChambers T removed)
    (tree : DualTree T.mesh Finset.univ removed) (hb : boundaryCount D.incident k = 4)
    (F : FourBankRectangles B)
    (hF : ∀ i t u, bandScore B i (F i (t, u)).val = t.val ∧
      ((F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1)) :
    ∃ (orders : FourBankChamberOrders B F) (capped : FourBankChamberIndex B → Bool),
      (∀ s, capped s = true ↔ s ∈ range (fourBankChamberLabel B)) ∧
      Nonempty (ChamberSourceDisk (fun i t u => (hF i t u).2) orders capped) := by
  classical
  have hb' : 1 < boundaryCount D.incident k := by rw [hb]; norm_num
  have horder (s : FourBankChamberIndex B) :=
    exists_actual_chamber_sector_order T.cells tree (capped_euler_eq_two T hb) hb'
      B.disk B.rim B.left B.right B.pairSlots B.width B.window B.bandsDisjoint F
      (fun i t u => (hF i t u).1) s.val s.property
  let orders : FourBankChamberOrders B F := fun s => Classical.choice (horder s)
  let capped (s : FourBankChamberIndex B) : Bool := decide (s ∈ range (fourBankChamberLabel B))
  exact ⟨orders, capped, fun s => by simp [capped],
    exists_chamberSourceDisk F hF B.bandsDisjoint (fun i => (B.window i).positive)
      (four_bank_band_midpoints_ne B) orders capped⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualDisk
