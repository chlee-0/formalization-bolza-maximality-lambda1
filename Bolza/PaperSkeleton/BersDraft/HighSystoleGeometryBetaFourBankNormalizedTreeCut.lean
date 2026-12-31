/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankFullSlotChart
public import Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankActualDisk
public import Bolza.G4AnnulusForestSlotSeparation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankNormalizedTreeCut

open Metric Model Geodesics
open CutMeshDualTree CutMeshEqualityPantsDisk CutMeshEqualityPantsEdgeInterval
open CutMeshEqualityPantsMarkedTransport (rimPoint)
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBandWindowMatch CutMeshPlanarNormalBridgeRim
open CutMeshPlanarNormalRimEndpoints (rimSlot)
open CutMeshPlanarNormalChamberSourceDisk CutMeshPlanarNormalNormalizedChamberDisk
open G4AnnulusForestSlotCoordinates
open HighSystoleGeometryBetaFourBankActualDisk HighSystoleGeometryBetaFourBankChambers
open HighSystoleGeometryBetaFourBankFullSlotChart HighSystoleGeometryBetaFourBankSourceMarks
open HighSystoleGeometryBetaFourBankTailCoordinates

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

/-- Read an original retained slot from the actual half-band label. -/
def fourBankHalfSlot (B : FourBankChambers T removed) (d : ForestLabel T removed → Bool)
    (i : ForestLabel T removed) (b : Bool) : RetainedSlot T.mesh removed :=
  bankSlot B (i, if b = d i then false else true)

theorem four_bank_half_slot_label (B : FourBankChambers T removed) (d : ForestLabel T removed → Bool)
    (i : ForestLabel T removed) (b : Bool) : slotLabel (fourBankHalfSlot B d i b) = i.val :=
  bankSlot_label B _

theorem four_bank_half_slot_read (B : FourBankChambers T removed) (d : ForestLabel T removed → Bool)
    (i : ForestLabel T removed) :
    fourBankHalfSlot B d i (d i) = B.left i ∧ fourBankHalfSlot B d i (!(d i)) = B.right i := by
  cases hi : d i <;> simp [fourBankHalfSlot, bankSlot, hi]

variable {B : FourBankChambers T removed} {F : FourBankRectangles B}
variable {hR : ∀ i t u, (F i (t, u)).val ∈ sphere (0 : ℂ) 1 ↔ u = 0 ∨ u = 1}
variable {orders : FourBankChamberOrders B F} {capped : FourBankChamberIndex B → Bool}
variable {A : ChamberSourceDisk hR orders capped}
variable {g : ChamberSector orders → unitInterval → unitInterval} {hm : ∀ j, Monotone (g j)}

/-- The normalized comparison reads the same parameter on the two
chosen forest arcs. The two side homeomorphisms fix the endpoints,
so the separate changes of parameter extend over the marked disk. -/
theorem exists_four_bank_normalized_treeCut {N : NormalizedChamberDisk A g hm}
    (tree : DualTree T.mesh Finset.univ removed) (M : MarkedSourceDisk T removed N.Source)
    (d : ForestLabel T removed → Bool)
    (W : ∀ i b, ForestSlot N i b (B.window i).levels)
    (hmark : ∀ (p : WindowSide T removed) (u : unitInterval),
      M.slot (bankSlot B p) (edgeInterval.symm u) =
        (W p.1 (if p.2 then !(d p.1) else d p.1)).arc (bankLevel B p u)) :
    ∃ J : TreeCut T.cells removed ≃ₜ N.Source,
      (∀ i b t, J (cutSide T.cells removed (fourBankHalfSlot B d i b).val (edgeInterval.symm t)) =
        (W i b).arc t) ∧
      (∀ (p : RetainedSlot T.mesh removed), slotLabel p ∈ T.mesh.boundaryEdges →
        ∀ t, J (cutSide T.cells removed p.val (edgeInterval.symm t)) = M.slot p (edgeInterval.symm t)) := by
  obtain ⟨H, hH, hCuff⟩ := exists_four_bank_full_slot_chart M B tree
  let J := (M.compare.trans H).trans (B.disk.symm.trans M.compare)
  have hround (p : RetainedSlot T.mesh removed) (t : unitInterval) :
      rimPoint (rimSlot T.cells B.disk B.rim p (edgeInterval.symm t)) =
        B.disk (cutSide T.cells removed p.val (edgeInterval.symm t)) :=
    Subtype.ext rfl
  have hpoint (p : WindowSide T removed) (t : unitInterval) :
      J (cutSide T.cells removed (bankSlot B p).val (edgeInterval.symm t)) =
        (W p.1 (if p.2 then !(d p.1) else d p.1)).arc t := by
    change M.compare (B.disk.symm (H (M.compare
      (cutSide T.cells removed (bankSlot B p).val (edgeInterval.symm t))))) = _
    rw [← M.slot_trace (bankSlot B p) (edgeInterval.symm t), hH p t,
      hround, B.disk.symm_apply_apply,
      ← M.slot_trace (bankSlot B p) (edgeInterval.symm ((bankLevel B p).symm t)),
      hmark, (bankLevel B p).apply_symm_apply]
  refine ⟨J, ?_, ?_⟩
  · intro i b t
    let p : WindowSide T removed := (i, if b = d i then false else true)
    have hbit : (if p.2 then !(d p.1) else d p.1) = b := by
      change (if (if b = d i then false else true) then !(d i) else d i) = b
      cases b <;> cases hi : d i <;> simp [hi]
    have he := hpoint p t
    rw [hbit] at he
    exact he
  · intro p hp t
    change M.compare (B.disk.symm (H (M.compare
      (cutSide T.cells removed p.val (edgeInterval.symm t))))) = _
    rw [← M.slot_trace p (edgeInterval.symm t), hCuff p hp t, hround, B.disk.symm_apply_apply,
      M.slot_trace p (edgeInterval.symm t)]

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankNormalizedTreeCut
