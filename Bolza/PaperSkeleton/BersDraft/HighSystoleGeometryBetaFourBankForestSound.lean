/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankNormalizedTreeCut
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankOriginalCuffRim
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestSlotSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankForestSound

open Set Metric Model Geodesics
open TorusTwoHoledCutMeshCore
open CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsZip
open CutMeshEqualityPantsChamberTargets CutMeshEqualityPantsForestSlotSewing CutMeshEqualityPantsForestClassSound
open CutMeshEqualityPantsCappedSectorFibresWave44 (cappedSectorAngle)
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalSphereCapInversion
open G4AnnulusForestSlotCoordinates
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankNormalizedTreeCut HighSystoleGeometryBetaFourBankOriginalCuffRim

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- The four-bank pasted map respects the original forest relation
on the normalized tree-cut chart. This includes the radius-zero ends
of every marked forest arc. -/
theorem four_bank_pasted_eq_of_forest_class {N : NormalizedChamberDisk A g hm}
    (hcapped : ∀ s, capped s = true → s ∈ range (fourBankChamberLabel B))
    (mark : ∀ i, FourBankCuffRim N i)
    (cap : (ForestLabel T removed → Bool) → Set ℂ) (Q : ∀ s, ChamberTarget A g hm cap s)
    (P : N.Source → OnePoint ℂ)
    (hbase : ∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((Q j.1).map j.2 x))
    (J : TreeCut T.cells removed ≃ₜ N.Source) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hslot : ∀ i b t, J (cutSide T.cells removed (fourBankHalfSlot B d i b).val (edgeInterval.symm t)) =
      (W i b).arc t)
    {x y : TreeCut T.cells removed}
    (he : Quot.mk (forestIdentification T.cells removed) x = Quot.mk (forestIdentification T.cells removed) y) :
    P (J x) = P (J y) := by
  have hcompression (s : FourBankChamberIndex B) (hs : capped s = true) :
      ∃ (n : ℕ) (a b : Fin (n + 1) → unitInterval) (hab : ∀ l, a l < b l),
        ∀ j, g ⟨s, j⟩ =
          cappedSectorAngle a b hab (orders s).marks j (A.angleChart ⟨s, j⟩) := by
    obtain ⟨i, rfl⟩ := hcapped s hs
    exact ⟨(T.mesh.cycle i).length, (mark i).left, (mark i).right, (mark i).lt,
      (mark i).compression⟩
  apply forest_class_eq_implies_map_eq T.cells B.left B.right B.pairSlots (P ∘ J) ?_ he
  intro i t
  change P (J (cutSide T.cells removed (B.left i).val (edgeInterval.symm t))) =
    P (J (cutSide T.cells removed (B.right i).val (edgeInterval.symm t)))
  have hread := four_bank_half_slot_read B d i
  rw [← hread.1, ← hread.2, hslot i (d i) t, hslot i (!(d i)) t]
  exact pasted_map_sews_forest_slot N cap Q hcompression P hbase hpatch i (B.window i).levels (W i) (d i) t

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankForestSound
