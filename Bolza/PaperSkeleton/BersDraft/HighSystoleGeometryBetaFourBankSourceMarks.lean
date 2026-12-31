/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutMeshCore
public import Bolza.CutMeshPlanarNormalEndpoint
public import Bolza.CutMeshPlanarNormalBridgeRim
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsArcAttachment
import all Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaMeshSewing

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankSourceMarks

open Model Geodesics Convexity
open CutMeshDualTree CutMeshCellRealization CutMeshEqualityPantsDisk CutMeshEqualityPantsZip
open CutMeshEqualityPantsArcAttachment (Disk)
open TorusTwoHoledCutMeshCore
open CutMeshPlanarNormalBridgeRim CutMeshPlanarNormalEndpoint
open HighSystoleGeometryBetaMeshSewing

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val} {D : Pieces c₀ α} {k : Fin D.count}
variable {T : PieceMesh D k} {removed : Finset (Fin T.e)}

/-- The marked source disk supplied by the sector attachment construction.
The retained slot trace is read in the original edge parameter. -/
structure MarkedSourceDisk (T : PieceMesh D k) (removed : Finset (Fin T.e))
    (Z : Type) [TopologicalSpace Z] where
  disk : Z ≃ₜ Disk
  compare : TreeCut T.cells removed ≃ₜ Z
  slot : RetainedSlot T.mesh removed → EdgeDomain → Z
  slot_trace : ∀ p t, slot p t = compare (cutSide T.cells removed p.val t)

theorem four_bank_forest_endpoint_iff (T : PieceMesh D k) {removed : Finset (Fin T.e)}
    (tree : DualTree T.mesh Finset.univ removed) (x y : RimEnd T.mesh removed) :
    Quot.mk (forestIdentification T.cells removed) (endPoint T.cells x) =
      Quot.mk (forestIdentification T.cells removed) (endPoint T.cells y) ↔
      endVertex T.cells x = endVertex T.cells y := by
  obtain ⟨E, hE⟩ := exists_sewn_homeomorph T
  let F := (forestZip_homeomorph T.cells tree).trans E
  let Q := Quot.mk (forestIdentification T.cells removed)
  have hread (p : RimEnd T.mesh removed) :
      F (Q (endPoint T.cells p)) = T.cells.vertexPoint (endVertex T.cells p) := by
    change E (forestZip_homeomorph T.cells tree (Q (Quot.mk _
      (slotPoint T.cells p.1.val (StdSimplex.single p.2))))) = _
    rw [forestZip_homeomorph_mk, hE, cutPoint_mk, facePoint_slotPoint, T.cells.edgeVertex] <;> rfl
  change Q (endPoint T.cells x) = Q (endPoint T.cells y) ↔ _
  calc
    _ ↔ F (Q (endPoint T.cells x)) = F (Q (endPoint T.cells y)) := F.injective.eq_iff.symm
    _ ↔ _ := by rw [hread, hread]; exact (realized_vertex_injective T.cells).eq_iff

/-- The class of a marked slot endpoint in the original sewing. -/
def MarkedSourceDisk.sewnEnd {Z : Type} [TopologicalSpace Z]
    (A : MarkedSourceDisk T removed Z) (x : RimEnd T.mesh removed) :
    ForestZip T.cells removed :=
  Quot.mk (forestIdentification T.cells removed)
    (A.compare.symm (A.slot x.1 (StdSimplex.single x.2)))

theorem marked_sewnEnd_eq_iff {Z : Type} [TopologicalSpace Z]
    (A : MarkedSourceDisk T removed Z) (tree : DualTree T.mesh Finset.univ removed)
    (x y : RimEnd T.mesh removed) :
    A.sewnEnd x = A.sewnEnd y ↔ endVertex T.cells x = endVertex T.cells y := by
  simpa only [MarkedSourceDisk.sewnEnd, A.slot_trace, A.compare.symm_apply_apply, endPoint] using
    four_bank_forest_endpoint_iff T tree x y

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaFourBankSourceMarks
