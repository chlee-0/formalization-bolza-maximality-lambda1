/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutFourBankComparison
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualFlagPlacement
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCuffParameters
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankEndpointCriterion
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankMarkedRim
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPasteOnMarkedSource
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPatchData
import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankSignedChart

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankComparisonProof

open Set
open CutMeshEqualityPantsLabelledTargetCaps
open CutMeshPlanarNormalBandWindowMatch
open G4AnnulusForestSlotCoordinates
open TorusTwoHoledCutFourBankComparison
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankActualFlagPlacement
open HighSystoleGeometryBetaFourBankChambers HighSystoleGeometryBetaFourBankCuffParameters
open HighSystoleGeometryBetaFourBankEndpointCriterion HighSystoleGeometryBetaFourBankMarkedRim
open HighSystoleGeometryBetaFourBankPasteOnMarkedSource HighSystoleGeometryBetaFourBankPatchData
open HighSystoleGeometryBetaFourBankRetainedRim HighSystoleGeometryBetaFourBankSignedChart
open HighSystoleGeometryBetaFourBankTailCoordinates

/-- Cut the actual four-bank mesh to its normalized marked disk and
descend the pasted map to the compact piece with all signed banks. -/
theorem four_bank_comparison : FourBankComparison := by
  classical
  intro S c₀ α D k T removed tree _hforest hb
  obtain ⟨B⟩ := exists_four_bank_chambers T tree hb
  obtain ⟨F, d, hF, hOutside, _, _⟩ := exists_four_bank_patch_data T tree B
  obtain ⟨orders, capped, hcap, ⟨A⟩⟩ := exists_four_bank_actual_disk B tree hb F hF
  have hc i : capped (fourBankChamberLabel B i) = true := (hcap _).mpr (mem_range_self i)
  obtain ⟨g, hg, hm, N, mark, hparam⟩ := exists_four_bank_cuff_rim_with_parameters B tree A hc
  have hlevel : ∀ (i : ForestLabel T removed) t u, bandScore B i (F i (t, u)).val = t.val :=
    fun i t u => (hF i t u).1
  let W (i : ForestLabel T removed) (b : Bool) : ForestSlot N i b (B.window i).levels :=
    Classical.choice (exists_forestSlot N hlevel B.bandsDisjoint (four_bank_band_midpoints_ne B)
      hg i b (B.window i).levels)
  have he := four_bank_endpoint_equivalence_of_forest_flags tree hb hlevel hcap mark hparam d W
    (fun i t => (hOutside i t).1) (fun i t => (hOutside i t).2)
    (fun p e => four_bank_actual_forest_flag_readout tree hlevel hcap mark hparam d
      (fun i t => (hOutside i t).1) (fun i t => (hOutside i t).2) p (W p.1 (forestRimBit d p)) e)
  obtain ⟨M, hmark⟩ := exists_four_bank_marked_source_disk tree mark hparam hc hg d W he
  obtain ⟨Q, P, hP, hbase, hpatch, hrange⟩ := exists_four_bank_paste_on_marked_source N hcap mark
  exact exists_four_bank_signed_chart_of_normalized_rim tree hb hlevel (fun s => (hcap s).mp) mark
    (labelledTargetCap B.chamber B.cap) Q hg P hP hrange hbase hpatch M d W hmark

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankComparisonProof
