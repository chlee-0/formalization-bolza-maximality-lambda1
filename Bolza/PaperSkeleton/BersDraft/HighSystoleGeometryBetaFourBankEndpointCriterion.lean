/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRetainedRim
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankForestEndpointMidpoint
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCuffEndpointReadout
public import Bolza.G4AnnulusEndpointOfPlacedFlags

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankEndpointCriterion

open Set Metric Model Geodesics Convexity
open CutMeshDualTree CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsForest
open TorusTwoHoledCutMeshCore
open TorusTwoHoledCutPieces (boundaryCount)
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBandPatchMap
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalEndpoint
open CutMeshPlanarNormalFiniteDiskCharts CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusCuffMidpointReadout G4AnnulusEndpointOfPlacedFlags G4AnnulusForestSlotCoordinates
open G4AnnulusNormalizedRadialSide G4AnnulusSectorTreeCutRim G4AnnulusTreeCutEndpointEquivalence
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankCuffEndpointReadout HighSystoleGeometryBetaFourBankForestEndpointMidpoint
open HighSystoleGeometryBetaFourBankOriginalCuffRim HighSystoleGeometryBetaFourBankRetainedRim
open HighSystoleGeometryBetaFourBankTailCoordinates

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

/-- The endpoint equivalence for the actual four-bank rim only needs the
placement of the forest flags. Cuff flags and both midpoint readouts follow
from the original slot charts. -/
theorem four_bank_endpoint_equivalence_of_forest_flags (tree : DualTree T.mesh Finset.univ removed)
    (hb : boundaryCount D.incident k = 4)
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (hcap : ∀ s, capped s = true ↔ s ∈ range (fourBankChamberLabel B))
    (mark : ∀ i, FourBankCuffRim N i) (hc : ∀ i l, Continuous ((mark i).param l))
    (d : ForestLabel T removed → Bool) (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hleft : ∀ i t, (halfBandDisk (F i) (d i) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.left i) (edgeInterval.symm ((B.window i).leftParam t)))
    (hright : ∀ i t, (halfBandDisk (F i) (!(d i)) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.right i) (edgeInterval.symm ((B.window i).rightParam t)))
    (hforest : ∀ (p : WindowSide T removed) (e : Fin 2), ∃ (j : ChamberSector orders) (u : unitInterval),
      sectorTreeCutRim T.cells B.disk A hlevel j u = endPoint T.cells (bankSlot B p, e) ∧
        (W p.1 (forestRimBit d p)).arc (bankLevel B p (edgeInterval (StdSimplex.single e))) =
          radialSide N j u 0) :
    TreeCutEndpointEquivalence T.cells (fourBankRetainedArc tree mark d W) := by
  refine treeCutEndpointEquivalence_of_placed_flags N tree B.rim hlevel B.bandsDisjoint
    B.left B.right B.width B.window (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fourBankChamberLabel B) (fun i => (mark i).left) (fun i => (mark i).right) (fun i => (mark i).lt)
    hcap ?_ (four_bank_forest_midpoint_placement d hleft hright)
    (four_bank_cuff_midpoint_placement tree hb hlevel mark hc) (fourBankRetainedArc tree mark d W) ?_
  · rintro i ⟨s, j⟩ hs
    change s = fourBankChamberLabel B i at hs
    subst s
    exact (mark i).compression j
  · rintro ⟨s, e⟩
    by_cases hs : slotLabel s ∈ forestEdges T.mesh removed
    · obtain ⟨p, hp⟩ := bankSlot_of_forest_label B s hs
      rw [← hp]
      obtain ⟨j, u, hj, hu⟩ := hforest p e
      exact ⟨j, u, hj, (four_bank_retained_arc_forest tree mark d W p _).trans hu⟩
    · obtain ⟨i, l, hi⟩ := retained_nonforest_slot_in_cuff_family tree (fun i => (mark i).slot)
        (fun i => (mark i).slot_label) s hs
      rw [← hi]
      exact ⟨cuffSector mark ⟨i, l⟩, (mark i).param l (edgeInterval (StdSimplex.single e)),
        four_bank_cuff_flag_placement hlevel (mark i) l e,
        four_bank_retained_arc_cuff tree mark d W ⟨i, l⟩ _⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankEndpointCriterion
