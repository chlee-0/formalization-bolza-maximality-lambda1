/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualForestTail
public import Bolza.CutMeshPlanarNormalChamberFrontier
import all Bolza.G4AnnulusActualTailFrontier
import all Bolza.G4AnnulusForestFlagPlacement
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSectorContactsWave44

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualTailFrontier

open Set Metric Model Geodesics
open CutMeshDualTree CutMeshEqualityPantsCircleInterval CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsSectorContactsWave44
open TorusTwoHoledCutMeshCore
open Bolza.G5FourBankCuffGap.Coordinates (bandLeft bandRight)
open CutMeshPlanarNormalBandAttachmentFibres CutMeshPlanarNormalBandDepth
open CutMeshPlanarNormalBandHalfPatches CutMeshPlanarNormalBandPatchMap
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalChamberFrontier CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalDiskChambers CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalSourceDiskForestWindow
open CutMeshPlanarNormalSphereCapInversion
open G4AnnulusActualTailFrontier G4AnnulusForestFlagPlacement G4AnnulusForestSlotCoordinates
open G4AnnulusNormalizedRadialSide
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankActualForestTail
open HighSystoleGeometryBetaFourBankChambers HighSystoleGeometryBetaFourBankRetainedRim
open HighSystoleGeometryBetaFourBankTailCoordinates
open HighSystoleGeometryBetaFourBankTargetOverlap (chamberClosure)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

/-- The actual closed forest tail is on the frontier of the sector
recognized at its original window corner. -/
theorem four_bank_forest_tail_on_sector_frontier
    (tree : DualTree T.mesh Finset.univ removed)
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (d : ForestLabel T removed → Bool)
    (hL : ∀ i t, (halfBandDisk (F i) (d i) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.left i) (edgeInterval.symm ((B.window i).leftParam t)))
    (hRight : ∀ i t, (halfBandDisk (F i) (!(d i)) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.right i) (edgeInterval.symm ((B.window i).rightParam t)))
    (p : WindowSide T removed) (W : ForestSlot N p.1 (forestRimBit d p) (B.window p.1).levels)
    (side : Bool) (t : unitInterval) :
    (fourBankForestTail B p side t).val ∈ frontier (chamberClosure B (W.sector side).1.val) := by
  let bit := forestRimBit d p
  let j := W.sector side
  let l := (B.window p.1).levels.symm (tailCorner side)
  have h := W.corner side
  change radialSide N j (W.angle side) 1 =
    familyBasePoint N.attach (bandMiddleSource F p.1 bit l) at h
  have hbase : A.attach.baseArc j (W.angle side) = bandMiddleSource F p.1 bit l :=
    ((normalizedSector_band_contact N j (bandMiddleSource F p.1 bit l) 1 (W.angle side)).mp h.symm).2.symm
  have hmid : (F p.1 (l, bandMiddle)).val ∈ frontier (chamberClosure B j.1.val) := by
    have he := A.projection j (W.angle side)
    rw [hbase, attachedBand_middle_image] at he
    exact (OnePoint.coe_eq_coe.mp he).symm ▸
      ((orders j.1).chart (circlePoint (A.angleChart j (W.angle side)).val)).property
  have hstart : (fourBankForestTail B p side 0).val ∈ chamberClosure B j.1.val := by
    rw [four_bank_forest_tail_corner d hL hRight p side]
    change (F p.1 (l, bandDepth bit 0)).val ∈ chamberClosure B j.1.val
    have hz := frontier_subset_closure (transverse_at_middle_on_frontier
      (fun i => (B.window i).positive) hR hlevel B.bandsDisjoint
      (four_bank_band_midpoints_ne B) j.1 p.1 l hmid (bandDepth bit 0))
    rw [closure_closure] at hz
    exact hz
  have hclose : (fourBankForestTail B p side t).val ∈ chamberClosure B j.1.val :=
    tail_in_closed_chamber (p := bandLeft B) (q := bandRight B) (r := fun i => (B.window i).width)
      (fun i => (B.window i).positive) j.1.val (fun v => (fourBankForestTail B p side v).val)
      (continuous_subtypeVal.comp (four_bank_forest_tail_continuous B p side)) hstart
      (fun v hv => ⟨sphere_subset_closedBall (four_bank_forest_tail_rim B p side v), fun hin => by
        obtain ⟨i, hi⟩ := mem_iUnion.mp hin
        exact four_bank_forest_tail_off_bands B tree p side hv i hi⟩) t
  change (fourBankForestTail B p side t).val ∈ frontier
    (closure (strictChamber (bandLeft B) (bandRight B) (fun i => (B.window i).width) j.1.val))
  change (fourBankForestTail B p side t).val ∈
    closure (strictChamber (bandLeft B) (bandRight B) (fun i => (B.window i).width) j.1.val) at hclose
  have hchamber := closure_strictChamber_eq_weak
    (bandLeft B) (bandRight B) (fun i => (B.window i).width) j.1.val j.1.property
  rw [hchamber] at hclose ⊢
  rw [frontier_weakChamber (bandLeft B) (bandRight B) (fun i => (B.window i).width)
    j.1.val (four_bank_band_midpoints_ne B)]
  exact ⟨hclose, Or.inl (four_bank_forest_tail_rim B p side t)⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualTailFrontier
