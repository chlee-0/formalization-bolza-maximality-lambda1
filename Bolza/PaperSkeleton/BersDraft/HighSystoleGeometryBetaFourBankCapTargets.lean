/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankOriginalCuffRim
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsChamberTargets

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCapTargets

open Set Metric Model Geodesics
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalDiskChambers
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalBandWindowMatch
open CutMeshEqualityPantsCappedSectorFibresWave44 (cappedSectorAngle)
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsLabelledTargetCaps
open CutMeshEqualityPantsSectorTarget
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankOriginalCuffRim HighSystoleGeometryBetaFourBankTargetOverlap
open Bolza.G5FourBankCuffGap.Coordinates (bandLeft bandRight)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- The actual cap assignment lies strictly inside its own chamber.
Every unlabelled chamber uses the empty cap. -/
theorem four_bank_labelled_cap_subset (B : FourBankChambers T removed)
    (s : ForestLabel T removed → Bool) :
    labelledTargetCap B.chamber B.cap s ⊆ interior (chamberClosure B s) := by
  by_cases hs : s ∈ range B.chamber
  · obtain ⟨i, rfl⟩ := hs
    rw [labelledTargetCap_label]
    exact (B.capProperties i).2.2.2.1
  · rw [labelledTargetCap_empty B.chamber B.cap hs]
    exact empty_subset _

/-- Select the maps on the four-bank sector sources. The cuff maps use
the actual cap and the compression already fixed on that disk. -/
theorem exists_four_bank_cap_target (N : NormalizedChamberDisk A g hm)
    (hcap : ∀ s, capped s = true ↔ s ∈ range (fourBankChamberLabel B))
    (marks : ∀ i, Nonempty (FourBankCuffRim N i)) (s : FourBankChamberIndex B) :
    Nonempty (ChamberTarget A g hm (labelledTargetCap B.chamber B.cap) s) := by
  have hc := strictChamber_closure_compact_convex (bandLeft B) (bandRight B)
    (fun i => (B.window i).width) s.val
  by_cases hs : s ∈ range (fourBankChamberLabel B)
  · obtain ⟨i, rfl⟩ := hs
    let s := fourBankChamberLabel B i
    have hb : capped s = true := (hcap s).mpr (mem_range_self i)
    have hK : labelledTargetCap B.chamber B.cap s.val = B.cap i :=
      labelledTargetCap_label B.chamber B.cap i
    obtain ⟨mark⟩ := marks i
    have hg : (fun j => g ⟨s, j⟩) = fun j =>
        cappedSectorAngle mark.left mark.right mark.lt (orders s).marks j (A.angleChart ⟨s, j⟩) :=
      funext fun j => mark.compression j
    have hp := B.capProperties i
    unfold ChamberTarget
    rw [show capped (fourBankChamberLabel B i) = true from hb,
      show labelledTargetCap B.chamber B.cap (fourBankChamberLabel B i).val = B.cap i from hK]
    exact exists_synchronized_capped_target mark.left mark.right mark.lt
      (fun j => A.angleChart ⟨s, j⟩) (fun j => A.angleChart_val ⟨s, j⟩)
      (fun j => g ⟨s, j⟩) (fun j => hm ⟨s, j⟩) hg hc.1 hc.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1
      (orders s).chart
  · have hb : capped s = false := by
      cases he : capped s
      · rfl
      · exact (hs ((hcap s).mp he)).elim
    have hn : s.val ∉ range B.chamber := by
      rintro ⟨i, hi⟩
      exact hs ⟨i, Subtype.ext hi⟩
    have hi := strictChamber_closure_interior_nonempty (bandLeft B) (bandRight B)
      (fun i => (B.window i).width) s.val s.property
    unfold ChamberTarget
    rw [hb, labelledTargetCap_empty B.chamber B.cap hn]
    exact exists_filled_target (fun j => A.angleChart ⟨s, j⟩) (fun j => g ⟨s, j⟩)
      (fun j => hm ⟨s, j⟩) hc.1 hc.2 hi (orders s).chart

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCapTargets
