/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankOriginalCuffRim
public import Bolza.G4AnnulusCuffMidpointReadout
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankEuler

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCuffEndpointReadout

open Set Metric Model Geodesics Convexity
open CutMeshDualTree CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsForest
open TorusTwoHoledCutMeshCore
open TorusTwoHoledCutPieces (boundaryCount)
open Bolza.G5FourBankCuffGap.Coordinates (bandLeft bandRight)
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalBridgeParameters (midpoint)
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalEndpoint CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalWholeCuffChambers
open G4AnnulusBandRimRetraction G4AnnulusCuffFlagReadout G4AnnulusCuffMidpointReadout
open G4AnnulusNormalizedRadialSide G4AnnulusSectorRimProjection G4AnnulusSectorTreeCutRim G4AnnulusSectorTurn
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankEuler HighSystoleGeometryBetaFourBankOriginalCuffRim
open HighSystoleGeometryBetaFourBankTailCoordinates (bandScore)
open HighSystoleGeometryBetaFourBankTargetOverlap (chamberClosure)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

/-- The strict chamber of an original cuff is the one assigned to its cap. -/
theorem four_bank_cuff_strict (B : FourBankChambers T removed)
    (tree : DualTree T.mesh Finset.univ removed) (hb : boundaryCount D.incident k = 4)
    (i : Fin (boundaryCount D.incident k)) :
    roundCuff T.cells B.disk B.rim i ⊆
      strictChamber (bandLeft B) (bandRight B) (fun l => (B.window l).width) (B.chamber i) := by
  obtain ⟨L, hL⟩ := whole_cuffs_in_distinct_chambers T.cells tree (capped_euler_eq_two T hb)
    B.disk B.rim B.left B.right B.pairSlots B.width B.window
  obtain ⟨z, hz⟩ := (hL i).1
  have hs : L i = B.chamber i := by
    by_contra hne
    have hzL : z ∈ chamberClosure B (L i) := subset_closure ((hL i).2 hz).1
    have hzB : z ∈ chamberClosure B (B.chamber i) := by
      have h := frontier_subset_closure (four_bank_cuff_frontier B i hz)
      simpa only [chamberClosure, closure_closure] using h
    exact disjoint_left.mp (strictChamber_closure_disjoint
      (bandLeft B) (bandRight B) (fun l => (B.window l).width)
      (fun l => (B.window l).positive) hne) hzL hzB
  intro z hz
  have h := ((hL i).2 hz).1
  rwa [hs] at h

variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

/-- Original cuff flags are placed on the same normalized sector as their slots. -/
theorem four_bank_cuff_flag_placement (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    {i : Fin (boundaryCount D.incident k)} (mark : FourBankCuffRim N i)
    (l : Fin ((T.mesh.cycle i).length + 1)) (e : Fin 2) :
    sectorTreeCutRim T.cells B.disk A hlevel ⟨fourBankChamberLabel B i, mark.sector l⟩
      (mark.param l (edgeInterval (StdSimplex.single e))) =
      endPoint T.cells (mark.slot l, e) := by
  let j : ChamberSector orders := ⟨fourBankChamberLabel B i, mark.sector l⟩
  have hj (t : unitInterval) : sectorFrontPoint A j (mark.param l t) =
      roundSlot T.cells B.disk B.rim (mark.slot l) (edgeInterval.symm t) := mark.outer_trace l t
  exact cuffSlot_retracted_flag (R := T.cells) (E := B.disk) B.rim A hlevel j
    (mark.param l) (mark.slot l) hj e

/-- The projected midpoint of a retained cuff slot is in its actual open
cuff interval. This is the cuff input of the original endpoint comparison. -/
theorem four_bank_cuff_midpoint_placement (tree : DualTree T.mesh Finset.univ removed)
    (hb : boundaryCount D.incident k = 4)
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (mark : ∀ i, FourBankCuffRim N i) (hc : ∀ i l, Continuous ((mark i).param l))
    (j : ChamberSector orders) (t : unitInterval) (s : RetainedSlot T.mesh removed)
    (hs : slotLabel s ∉ forestEdges T.mesh removed)
    (he : (bandRetraction F (A.attach.baseArc j t)).val = roundSlot T.cells B.disk B.rim s midpoint) :
    ∃ i, j.1 = fourBankChamberLabel B i ∧ ∃ l,
      (sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j) t ∈ Ioo ((mark i).left l) ((mark i).right l) := by
  have hopen (i : Fin (boundaryCount D.incident k)) (l : Fin ((T.mesh.cycle i).length + 1)) :=
    cuffSlot_midpoint_in_open_angle A ⟨fourBankChamberLabel B i, (mark i).sector l⟩
      ((mark i).param l) (hc i l)
      (fun x y h => ((mark i).closed_arc l).injective
        (congrArg (fun u => radialSide N ⟨fourBankChamberLabel B i, (mark i).sector l⟩ u 0) h))
      ((mark i).left l) ((mark i).right l) ((mark i).angle_range l)
  obtain ⟨i, l, hj, _, hangle⟩ := sector_cuff_midpoint_readout tree B.rim A hlevel
    (fourBankChamberLabel B) (four_bank_cuff_strict B tree hb) (fun i => (mark i).slot)
    (fun i => (mark i).sector) (fun i => (mark i).param) (fun i => (mark i).left)
    (fun i => (mark i).right) (fun i => (mark i).slot_label) (fun i => (mark i).outer_trace)
    hopen j t s hs he
  exact ⟨i, congrArg Sigma.fst hj, l, hangle⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCuffEndpointReadout
