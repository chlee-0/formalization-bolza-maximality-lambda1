/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualTailFrontier
public import Bolza.G4AnnulusForestFlagCompression
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCuffAngleAvoidance
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualFlagPlacement

open Set Metric Model Geodesics Convexity
open CutMeshDualTree CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsArcAttachment (leftPoint rightPoint)
open TorusTwoHoledCutMeshCore
open TorusTwoHoledCutPieces (boundaryCount)
open CutMeshEqualityPantsForest CutMeshPlanarNormalBandPatchMap CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalBandSourceDisk CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalCuffAngularLength CutMeshPlanarNormalEndpoint CutMeshPlanarNormalForestWindows
open CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusActualTailParameter G4AnnulusBandRimRetraction G4AnnulusForestFlagCompression
open G4AnnulusForestSlotCoordinates G4AnnulusNormalizedRadialSide G4AnnulusSectorTreeCutRim G4AnnulusSectorTurn
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankActualForestTail
open HighSystoleGeometryBetaFourBankActualTailFrontier HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankCuffAngleAvoidance HighSystoleGeometryBetaFourBankOriginalCuffRim
open HighSystoleGeometryBetaFourBankRetainedRim HighSystoleGeometryBetaFourBankTailCoordinates

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

private theorem retracted_forest_trace_on_slot
    (p : WindowSide T removed) (bit side : Bool)
    (hcorner : fourBankForestTail B p side 0 =
      outerBandPoint F p.1 bit ((B.window p.1).levels.symm (tailCorner side)))
    (j : ChamberSector orders) (w : unitInterval)
    (htrace : (∃ t, A.attach.baseArc j w = leftPoint _ _ (fourBankForestTail B p side t)) ∨
      ∃ t, A.attach.baseArc j w =
        rightPoint _ _ ⟨p.1, bit, (B.window p.1).levels.symm (tailCorner side), t⟩) :
    ∃ v, (bandRetraction F (A.attach.baseArc j w)).val = bankRim B p v := by
  rcases htrace with ⟨t, ht⟩ | ⟨t, ht⟩
  · refine ⟨(bankLevel B p).symm (tailParameter side t), ?_⟩
    rw [ht, bandRetraction_left]
    rfl
  · refine ⟨(bankLevel B p).symm (tailParameter side 0), ?_⟩
    rw [ht, bandRetraction_right]
    rw [← hcorner]
    rfl

private theorem capped_forest_trace_data
    (p : WindowSide T removed) (bit side : Bool)
    (hcorner : fourBankForestTail B p side 0 =
      outerBandPoint F p.1 bit ((B.window p.1).levels.symm (tailCorner side)))
    {i : Fin (boundaryCount D.incident k)} (mark : FourBankCuffRim N i)
    (hc : ∀ l, Continuous (mark.param l))
    (j : ChamberSector orders) (hi : j.1 = fourBankChamberLabel B i) :
    let θ := sectorTurn (orders j.1).marks j.2 ∘ A.angleChart j
    (g j = cuffAngle mark.left mark.right mark.lt ∘ θ) ∧
    (∀ w, ((∃ t, A.attach.baseArc j w = leftPoint _ _ (fourBankForestTail B p side t)) ∨
        ∃ t, A.attach.baseArc j w =
          rightPoint _ _ ⟨p.1, bit, (B.window p.1).levels.symm (tailCorner side), t⟩) →
      ∀ l, θ w ∉ Ioo (mark.left l) (mark.right l)) := by
  obtain ⟨s, l⟩ := j
  change s = fourBankChamberLabel B i at hi
  subst s
  refine ⟨mark.compression l, ?_⟩
  intro w htrace a
  obtain ⟨v, hv⟩ := retracted_forest_trace_on_slot p bit side hcorner _ w htrace
  have hs : slotLabel (bankSlot B p) ∈ forestEdges T.mesh removed := by
    rw [bankSlot_label]
    exact p.1.property
  exact four_bank_forest_trace_avoids_open_cuff mark hc l w (bankSlot B p) hs v hv a

/-- Place one forest flag on the actual four-cuff disk, using the same
closed-tail compression as the annulus proof. -/
theorem four_bank_actual_forest_flag_placement
    (tree : DualTree T.mesh Finset.univ removed)
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (hcap : ∀ s, capped s = true ↔ s ∈ range (fourBankChamberLabel B))
    (mark : ∀ i, FourBankCuffRim N i) (hc : ∀ i l, Continuous ((mark i).param l))
    (d : ForestLabel T removed → Bool)
    (hL : ∀ i t, (halfBandDisk (F i) (d i) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.left i) (edgeInterval.symm ((B.window i).leftParam t)))
    (hRight : ∀ i t, (halfBandDisk (F i) (!(d i)) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.right i) (edgeInterval.symm ((B.window i).rightParam t)))
    (p : WindowSide T removed) (W : ForestSlot N p.1 (forestRimBit d p) (B.window p.1).levels)
    (side : Bool) :
    ∃ u, sectorTreeCutRim T.cells B.disk A hlevel (W.sector side) u =
        endPoint T.cells (bankSlot B p, if side then 1 else 0) ∧
      radialSide N (W.sector side) u 0 = W.arc (if side then 1 else 0) := by
  let flag : RimEnd T.mesh removed := (bankSlot B p, if side then 1 else 0)
  let tail := fourBankForestTail B p side
  have hfront := four_bank_forest_tail_on_sector_frontier tree hlevel d hL hRight p W side
  have hcorner := four_bank_forest_tail_corner d hL hRight p side
  have hpq := four_bank_band_midpoints_ne B
  by_cases hj : capped (W.sector side).1 = true
  · obtain ⟨i, hi⟩ := (hcap _).mp hj
    obtain ⟨hcomp, hgap⟩ := capped_forest_trace_data p (forestRimBit d p) side hcorner
      (mark i) (hc i) (W.sector side) hi.symm
    exact forestFlag_capped_placement B.rim hlevel B.bandsDisjoint hpq W side flag tail
      (four_bank_forest_tail_continuous B p side) (four_bank_forest_tail_rim B p side) hfront
      hcorner (four_bank_forest_tail_flag B p side) (mark i).left (mark i).right (mark i).lt hcomp hgap
  · have hfalse : capped (W.sector side).1 = false := by
      cases hz : capped (W.sector side).1
      · rfl
      · exact (hj hz).elim
    exact forestFlag_filled_placement B.rim hlevel B.bandsDisjoint hpq W side flag tail
      (four_bank_forest_tail_continuous B p side) (four_bank_forest_tail_rim B p side) hfront
      hcorner (four_bank_forest_tail_flag B p side) hfalse

/-- Read both forest flags in the original retained-slot coordinate. -/
theorem four_bank_actual_forest_flag_readout
    (tree : DualTree T.mesh Finset.univ removed)
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (hcap : ∀ s, capped s = true ↔ s ∈ range (fourBankChamberLabel B))
    (mark : ∀ i, FourBankCuffRim N i) (hc : ∀ i l, Continuous ((mark i).param l))
    (d : ForestLabel T removed → Bool)
    (hL : ∀ i t, (halfBandDisk (F i) (d i) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.left i) (edgeInterval.symm ((B.window i).leftParam t)))
    (hRight : ∀ i t, (halfBandDisk (F i) (!(d i)) (t, 0)).val =
      roundSlot T.cells B.disk B.rim (B.right i) (edgeInterval.symm ((B.window i).rightParam t)))
    (p : WindowSide T removed) (W : ForestSlot N p.1 (forestRimBit d p) (B.window p.1).levels)
    (e : Fin 2) :
    ∃ (j : ChamberSector orders) (u : unitInterval),
      sectorTreeCutRim T.cells B.disk A hlevel j u = endPoint T.cells (bankSlot B p, e) ∧
        W.arc (bankLevel B p (edgeInterval (StdSimplex.single e))) = radialSide N j u 0 := by
  have hflag (b : Bool) := four_bank_actual_forest_flag_placement tree hlevel hcap mark hc d hL hRight p W b
  fin_cases e
  · obtain ⟨u, h₀, h₁⟩ := hflag false
    refine ⟨W.sector false, u, h₀, ?_⟩
    change W.arc (bankLevel B p (edgeInterval (StdSimplex.single 0))) = _
    rw [edgeInterval_single_zero, bankLevel_zero B p]
    exact h₁.symm
  · obtain ⟨u, h₀, h₁⟩ := hflag true
    refine ⟨W.sector true, u, h₀, ?_⟩
    change W.arc (bankLevel B p (edgeInterval (StdSimplex.single 1))) = _
    rw [edgeInterval_single_one, bankLevel_one B p]
    exact h₁.symm

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualFlagPlacement
