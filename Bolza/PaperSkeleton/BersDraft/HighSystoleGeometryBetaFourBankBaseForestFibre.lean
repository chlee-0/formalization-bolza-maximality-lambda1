/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankNormalizedTreeCut
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsMarkedWindowFibre

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankBaseForestFibre

open Set Metric Model Geodesics
open TorusTwoHoledCutMeshCore
open CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsZip
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsMarkedWindowFibre
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalLevelWindow CutMeshPlanarNormalNormalizedChamberDisk
open CutMeshPlanarNormalSourceDiskForestWindow CutMeshPlanarNormalSphereCapInversion
open G4AnnulusForestSlotCoordinates
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankNormalizedTreeCut

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- A collision with the attached base gives equality of the original
forest classes. The band window is read through the normalized slots. -/
theorem four_bank_forest_class_of_base_collision {N : NormalizedChamberDisk A g hm}
    (cap : (ForestLabel T removed → Bool) → Set ℂ) (Q : ∀ s, ChamberTarget A g hm cap s)
    (hg : ∀ j, Continuous (g j)) (P : N.Source → OnePoint ℂ)
    (hbase : ∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((Q j.1).map j.2 x))
    (J : TreeCut T.cells removed ≃ₜ N.Source) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hslot : ∀ i b t, J (cutSide T.cells removed (fourBankHalfSlot B d i b).val (edgeInterval.symm t)) =
      (W i b).arc t)
    (x : BandAttachment F) (y : N.Source) (he : P (familyBasePoint N.attach x) = P y) :
    Quot.mk (forestIdentification T.cells removed) (J.symm (familyBasePoint N.attach x)) =
      Quot.mk (forestIdentification T.cells removed) (J.symm y) := by
  have hy : P (familyBasePoint N.attach x) = P (J (J.symm y)) := by
    simpa only [J.apply_symm_apply] using he
  exact forest_class_of_base_collision N T.cells B.bandsDisjoint (four_bank_band_midpoints_ne B)
    cap Q hg P hbase hpatch J (fourBankHalfSlot B d)
    (fun i b => by
      rw [four_bank_half_slot_label B d i b]
      exact i.property)
    (fun i b => (four_bank_half_slot_label B d i b).trans (four_bank_half_slot_label B d i (!b)).symm)
    (fun i => (B.window i).levels)
    (fun i b z => (hslot i b (windowParameter z)).trans ((W i b).middle z)) x (J.symm y) hy

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankBaseForestFibre
