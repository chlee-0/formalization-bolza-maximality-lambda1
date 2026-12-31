/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualDisk
public import Bolza.G4AnnulusBandRimRetraction
import Bolza.CutMeshPlanarNormalBandDepth

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankForestEndpointMidpoint

open Set Model Geodesics
open CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsForest
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBandDepth CutMeshPlanarNormalBandPatchMap
open CutMeshPlanarNormalBandSourceDisk
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalBridgeParameters (midpoint)
open CutMeshPlanarNormalForestWindows CutMeshPlanarNormalLevelWindow
open G4AnnulusBandRimRetraction
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankTailCoordinates

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}

/-- Read the outside of each actual half-band in the normalized parameter
of its original retained slot. This includes both transverse corners. -/
theorem four_bank_outside_slot_trace (d : ForestLabel T removed → Bool)
    (hL : ∀ i t, (halfBandDisk (F i) (d i) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.left i) (edgeInterval.symm ((B.window i).leftParam t)))
    (hR : ∀ i t, (halfBandDisk (F i) (!(d i)) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.right i) (edgeInterval.symm ((B.window i).rightParam t)))
    (p : WindowSide T removed) (t : LevelInterval (B.window p.1).width) :
    (outerBandPoint F p.1 (if p.2 then !(d p.1) else d p.1) t).val =
      bankRim B p ((bankLevel B p).symm (windowParameter ((B.window p.1).levels t))) := by
  obtain ⟨i, bit⟩ := p
  cases bit
  · have ht := congrArg (B.window i).leftMap.symm ((B.window i).left_match t)
    rw [(B.window i).leftMap.symm_apply_apply] at ht
    change (halfBandDisk (F i) (d i) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.left i)
        (edgeInterval.symm ((B.window i).leftMap.symm (windowParameter ((B.window i).levels t))))
    rw [← ht]
    exact hL i t
  · have ht := congrArg (B.window i).rightMap.symm ((B.window i).right_match t)
    rw [(B.window i).rightMap.symm_apply_apply] at ht
    change (halfBandDisk (F i) (!(d i)) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.right i)
        (edgeInterval.symm ((B.window i).rightMap.symm (windowParameter ((B.window i).levels t))))
    rw [← ht]
    exact hR i t

/-- A forest slot midpoint is read at level zero in its own half-band,
so the band projection excludes it from every sector gap. -/
theorem four_bank_forest_midpoint_placement (d : ForestLabel T removed → Bool)
    (hL : ∀ i t, (halfBandDisk (F i) (d i) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.left i) (edgeInterval.symm ((B.window i).leftParam t)))
    (hR : ∀ i t, (halfBandDisk (F i) (!(d i)) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.right i) (edgeInterval.symm ((B.window i).rightParam t)))
    (s : RetainedSlot T.mesh removed) (hs : slotLabel s ∈ forestEdges T.mesh removed) :
    ∃ (i : ForestLabel T removed) (bit : Bool) (t : LevelInterval (B.window i).width),
      t ∈ bandLevelInterior (B.window i).width ∧
      (outerBandPoint F i bit t).val = roundSlot T.cells B.disk B.rim s midpoint := by
  obtain ⟨⟨i, b⟩, e⟩ := bankSlot_of_forest_label B s hs
  rw [← e]
  let t := levelZero (B.window i).positive
  have ht : t ∈ bandLevelInterior (B.window i).width :=
    ⟨(neg_lt_zero.mpr (B.window i).positive).ne', (B.window i).positive.ne⟩
  cases b
  · refine ⟨i, d i, t, ht, ?_⟩
    change (halfBandDisk (F i) (d i) (t, 0)).val = roundSlot T.cells B.disk B.rim (B.left i) midpoint
    rw [hL i t, (B.window i).left_midpoint, edgeInterval.symm_apply_apply]
  · refine ⟨i, !(d i), t, ht, ?_⟩
    change (halfBandDisk (F i) (!(d i)) (t, 0)).val = roundSlot T.cells B.disk B.rim (B.right i) midpoint
    rw [hR i t, (B.window i).right_midpoint, edgeInterval.symm_apply_apply]

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankForestEndpointMidpoint
