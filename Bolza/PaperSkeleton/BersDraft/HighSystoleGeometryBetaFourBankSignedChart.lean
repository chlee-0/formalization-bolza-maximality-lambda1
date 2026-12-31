/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankZeroTurn
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankCompactChart
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankLabels
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankPasting

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankSignedChart

open Set Metric Topology Model Geodesics
open TorusTwoHoledCutMeshCore TorusTwoHoledCutPieces
open TorusTwoHoledGeomMinimum (fourHoledRegion)
open TorusTwoHoledCutModelBoundary (modelBank)
open CutMeshDualTree CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval CutMeshEqualityPantsZip
open CutMeshEqualityPantsArcAttachment (Disk)
open CutMeshEqualityPantsChamberTargets
open CutMeshPlanarNormalBandAttachment CutMeshPlanarNormalBandWindowMatch
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalFiniteDiskAssembly
open CutMeshPlanarNormalNormalizedChamberDisk CutMeshPlanarNormalSphereCapInversion
open G4AnnulusForestSlotCoordinates
open HighSystoleGeometryBetaMeshSewing
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankCompactChart HighSystoleGeometryBetaFourBankLabels
open HighSystoleGeometryBetaFourBankNormalizedTreeCut HighSystoleGeometryBetaFourBankOriginalCuffRim
open HighSystoleGeometryBetaFourBankPasting HighSystoleGeometryBetaFourBankZeroTurn
open HighSystoleGeometryBetaFourBankSourceMarks
open HighSystoleGeometryBetaFourBankTailCoordinates (WindowSide bankSlot bankLevel bandScore)

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}
variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- Descend the actual four-cap paste using its proved forest fibres,
then read the four signed banks on the original compact piece. -/
theorem exists_four_bank_signed_chart_of_normalized_rim {N : NormalizedChamberDisk A g hm}
    (tree : DualTree T.mesh Finset.univ removed) (hb : boundaryCount D.incident k = 4)
    (hlevel : ∀ i t u, bandScore B i (F i (t, u)).val = t.val)
    (hcapped : ∀ s, capped s = true → s ∈ range (fourBankChamberLabel B))
    (mark : ∀ i, FourBankCuffRim N i)
    (cap : (ForestLabel T removed → Bool) → Set ℂ) (Q : ∀ s, ChamberTarget A g hm cap s)
    (hg : ∀ j, Continuous (g j)) (P : N.Source → OnePoint ℂ)
    (hP : Continuous P) (hrange : range P = (⋃ i, includeComplex '' interior (B.cap i))ᶜ)
    (hbase : ∀ x, P (familyBasePoint N.attach x) = attachedBandMap F hR x)
    (hpatch : ∀ j x, P (familyPatchPoint N.attach j x) = includeComplex ((Q j.1).map j.2 x))
    (M : MarkedSourceDisk T removed N.Source) (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hmark : ∀ (p : WindowSide T removed) (u : unitInterval),
      M.slot (bankSlot B p) (edgeInterval.symm u) =
        (W p.1 (if p.2 then !(d p.1) else d p.1)).arc (bankLevel B p u)) :
    ∃ (E : D.piece k ≃ₜ fourHoledRegion) (label : Fin (boundaryCount D.incident k) ≃ Fin 4),
      ∀ i, E '' ((Subtype.val : D.piece k → S.val.carrier) ⁻¹'
        bank D.collars (T.cuffLabel i).val) = modelBank (label i) := by
  obtain ⟨J, hslot, _⟩ := exists_four_bank_normalized_treeCut tree M d W hmark
  let R : TreeCut T.cells removed ≃ₜ Disk := J.trans N.disk
  let patch : Unit → Set Disk := fun _ => univ
  let f : ∀ i : Unit, ↥(patch i) → OnePoint ℂ := fun _ x => P (N.disk.symm x.val)
  have hcover : (⋃ i, patch i) = univ := by
    apply eq_univ_of_forall
    intro x
    exact mem_iUnion.mpr ⟨(), mem_univ x⟩
  have hpair (i j : Unit) (x : patch i) (y : patch j) :
      f i x = f j y ↔ Quot.mk (forestIdentification T.cells removed) (R.symm x.val) =
        Quot.mk (forestIdentification T.cells removed) (R.symm y.val) :=
    four_bank_pasted_forest_fibre hlevel hcapped mark cap Q hg P hbase hpatch J d W hslot
      (N.disk.symm x.val) (N.disk.symm y.val)
  obtain ⟨U, hU, hUrange⟩ := exists_embedding_of_patch_fibres T tree R patch
    (fun _ => isClosed_univ) hcover f
    (fun _ => hP.comp (N.disk.symm.continuous.comp continuous_subtypeVal)) hpair
  have hUP : range U = range P := by
    rw [hUrange]
    ext z
    constructor
    · intro hz
      obtain ⟨i, x, rfl⟩ := mem_iUnion.mp hz
      exact mem_range_self _
    · rintro ⟨x, rfl⟩
      exact mem_iUnion.mpr ⟨(), ⟨⟨N.disk x, mem_univ _⟩, congrArg P (N.disk.symm_apply_apply x)⟩⟩
  let e := finCongr hb.symm
  have hcaps : range U = (⋃ i : Fin 4, includeComplex '' interior ((B.cap ∘ e) i))ᶜ :=
    (hUP.trans hrange).trans (congrArg (fun V : Set (OnePoint ℂ) => Vᶜ)
      (e.surjective.iUnion_comp (fun i => includeComplex '' interior (B.cap i)))).symm
  obtain ⟨H⟩ := exists_compact_chart_of_cap_embedding U hU (B.cap ∘ e)
    (fun i => (B.capProperties (e i)).1) (fun i => (B.capProperties (e i)).2.1)
    (fun i => (B.capProperties (e i)).2.2.1)
    (fun _ _ h => B.capsDisjoint (fun he => h (e.injective he))) hcaps
  obtain ⟨E, _⟩ := exists_sewn_bank_homeomorph T tree
  obtain ⟨label, hlabel⟩ := exists_labels_of_compact_comparison T hb (E.symm.trans H)
  exact ⟨E.symm.trans H, label, hlabel⟩

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankSignedChart
