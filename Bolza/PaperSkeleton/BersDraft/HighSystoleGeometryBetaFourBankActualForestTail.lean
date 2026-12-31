/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankForestEndpointMidpoint
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRetainedRim
public import Bolza.G4AnnulusActualTailParameter
import Bolza.CutMeshPlanarNormalRimSlotCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualForestTail

open Set Metric Model Geodesics Convexity
open CutMeshDualTree CutMeshEqualityPantsEdgeInterval
open HyperellipticQuotientSphereTwoCells (Disk)
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBandPatchMap CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalRimSlotCover
open CutMeshPlanarNormalLevelWindow
open G4AnnulusActualTailParameter G4AnnulusForestSlotCoordinates
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankForestEndpointMidpoint HighSystoleGeometryBetaFourBankRetainedRim
open HighSystoleGeometryBetaFourBankTailCoordinates

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}

/-- The closed tail starts at the window corner and ends at the original flag. -/
def fourBankForestTail (B : FourBankChambers T removed) (p : WindowSide T removed)
    (side : Bool) (t : unitInterval) : Disk :=
  ⟨bankRim B p ((bankLevel B p).symm (tailParameter side t)),
    sphere_subset_closedBall (roundSlot_mem_sphere T.cells B.disk B.rim _ _)⟩

theorem four_bank_forest_tail_rim (B : FourBankChambers T removed) (p : WindowSide T removed)
    (side : Bool) (t : unitInterval) : (fourBankForestTail B p side t).val ∈ sphere (0 : ℂ) 1 :=
  roundSlot_mem_sphere T.cells B.disk B.rim _ _

theorem four_bank_forest_tail_continuous (B : FourBankChambers T removed)
    (p : WindowSide T removed) (side : Bool) : Continuous (fourBankForestTail B p side) :=
  ((roundSlot_continuous T.cells B.disk B.rim (bankSlot B p)).comp
    (edgeInterval.symm.continuous.comp ((bankLevel B p).symm.continuous.comp
      (tailParameter_continuous side)))).subtype_mk _

theorem four_bank_forest_tail_corner (d : ForestLabel T removed → Bool)
    (hL : ∀ i t, (halfBandDisk (F i) (d i) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.left i) (edgeInterval.symm ((B.window i).leftParam t)))
    (hR : ∀ i t, (halfBandDisk (F i) (!(d i)) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.right i) (edgeInterval.symm ((B.window i).rightParam t)))
    (p : WindowSide T removed) (side : Bool) :
    fourBankForestTail B p side 0 =
      outerBandPoint F p.1 (forestRimBit d p) ((B.window p.1).levels.symm (tailCorner side)) := by
  apply Subtype.ext
  change bankRim B p ((bankLevel B p).symm (tailParameter side 0)) = _
  rw [tailParameter_corner]
  have h := four_bank_outside_slot_trace d hL hR p ((B.window p.1).levels.symm (tailCorner side))
  rw [(B.window p.1).levels.apply_symm_apply] at h
  exact h.symm

theorem four_bank_forest_tail_flag (B : FourBankChambers T removed)
    (p : WindowSide T removed) (side : Bool) :
    (fourBankForestTail B p side 1).val =
      roundSlot T.cells B.disk B.rim (bankSlot B p) (StdSimplex.single (if side then 1 else 0)) := by
  change roundSlot T.cells B.disk B.rim (bankSlot B p)
    (edgeInterval.symm ((bankLevel B p).symm (tailParameter side 1))) = _
  have hEnd : bankLevel B p (if side then 1 else 0) = (if side then 1 else 0) := by
    cases side
    · exact bankLevel_zero B p
    · exact bankLevel_one B p
  have h := (bankLevel B p).symm_apply_apply (if side then 1 else 0)
  rw [hEnd] at h
  rw [tailParameter_end, h]
  cases side
  · exact congrArg (roundSlot T.cells B.disk B.rim (bankSlot B p))
      ((congrArg edgeInterval.symm edgeInterval_single_zero.symm).trans (edgeInterval.symm_apply_apply _))
  · exact congrArg (roundSlot T.cells B.disk B.rim (bankSlot B p))
      ((congrArg edgeInterval.symm edgeInterval_single_one.symm).trans (edgeInterval.symm_apply_apply _))

/-- The open part of the original tail misses every closed band. -/
theorem four_bank_forest_tail_off_bands (B : FourBankChambers T removed)
    (tree : DualTree T.mesh Finset.univ removed) (p : WindowSide T removed) (side : Bool)
    {t : unitInterval} (ht : t ≠ 0) (i : ForestLabel T removed) :
    (fourBankForestTail B p side t).val ∉ bandSet B i := by
  let u := (bankLevel B p).symm (tailParameter side t)
  change bankRim B p u ∉ bandSet B i
  by_cases he : p.1 = i
  · subst i
    intro h
    obtain ⟨l, hl⟩ := (bankRim_window B tree p u).1.mp h
    change bankLevel B p ((bankLevel B p).symm (tailParameter side t)) = _ at hl
    rw [(bankLevel B p).apply_symm_apply] at hl
    exact tailParameter_off_window side ht ((B.window p.1).levels l) hl
  · have hleft : bankSlot B p ≠ B.left i := fun h =>
      he (Subtype.ext ((bankSlot_label B p).symm.trans
        ((congrArg slotLabel h).trans (B.pairSlots i).2.1)))
    have hright : bankSlot B p ≠ B.right i := fun h =>
      he (Subtype.ext ((bankSlot_label B p).symm.trans
        ((congrArg slotLabel h).trans (B.pairSlots i).2.2)))
    exact roundSlot_avoids_other_band T.cells B.disk B.rim _ _ (B.window i) hleft hright _

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualForestTail
