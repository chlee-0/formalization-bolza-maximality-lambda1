/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankRimSeparation
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankSourceMarks
public import Bolza.G4AnnulusTreeCutEndpointEquivalence
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedEndpointGlue

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankMarkedRim

open Set Metric Model Geodesics
open CutMeshDualTree CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsMarkedEndpointGlue
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalChamberSourceDisk
open CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusForestSlotCoordinates G4AnnulusTreeCutEndpointEquivalence
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankOriginalCuffRim HighSystoleGeometryBetaFourBankRetainedRim
open HighSystoleGeometryBetaFourBankRimSeparation HighSystoleGeometryBetaFourBankSourceMarks
open HighSystoleGeometryBetaFourBankTailCoordinates

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}
variable {N : NormalizedChamberDisk A g hm}

/-- Transport the actual retained rim to the normalized disk once its
original endpoint flags are identified. Forest slots retain exactly the
traces consumed by the signed chart. -/
theorem exists_four_bank_marked_source_disk (tree : DualTree T.mesh Finset.univ removed)
    (mark : ∀ i, FourBankCuffRim N i) (hc : ∀ i l, Continuous ((mark i).param l))
    (hcap : ∀ i, capped (fourBankChamberLabel B i) = true) (hg : ∀ j, Continuous (g j))
    (d : ForestLabel T removed → Bool) (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (he : TreeCutEndpointEquivalence T.cells (fourBankRetainedArc tree mark d W)) :
    ∃ M : MarkedSourceDisk T removed N.Source,
      ∀ (p : WindowSide T removed) (t : unitInterval),
        M.slot (bankSlot B p) (edgeInterval.symm t) =
          (W p.1 (forestRimBit d p)).arc (bankLevel B p t) := by
  let a := fourBankRetainedArc tree mark d W
  obtain ⟨J, hJ⟩ := exists_treeCut_comparison_of_endpoint_equiv T.cells tree B.disk B.rim N.disk a
    (fun s => (four_bank_retained_arc_properties tree mark d W s).2.2)
    (fun s => (four_bank_retained_arc_properties tree mark d W s).1)
    (fun s => (four_bank_retained_arc_properties tree mark d W s).2.1)
    (four_bank_retained_arc_open_separated tree mark hc hcap hg d W) he
  refine ⟨⟨N.disk, J, fun p t => a p (edgeInterval t), ?_⟩, ?_⟩
  · intro p t
    simpa only [edgeInterval.symm_apply_apply] using (hJ p (edgeInterval t)).symm
  · intro p t
    change a (bankSlot B p) (edgeInterval (edgeInterval.symm t)) = _
    rw [edgeInterval.apply_symm_apply]
    exact four_bank_retained_arc_forest tree mark d W p t

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankMarkedRim
