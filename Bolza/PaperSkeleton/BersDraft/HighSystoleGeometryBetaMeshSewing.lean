/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutMeshCore
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
import Bolza.TorusTwoHoledGeomIndexedCornerChains
import all Bolza.TorusSideHandleFaceCover
import all Bolza.TorusTwoHoledCutIndexedDouble

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaMeshSewing

open Set Function Topology Model Geodesics
open CutMeshBase CutMeshCellRealization CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsSewnFibres CutMeshEqualityPantsZip
open TorusTwoHoledCutMeshCore TorusTwoHoledCutPieces
open TorusSideHandleFaceCover

variable {S : GenusTwo} {c₀ α : SimpleGeodesic S.val}
variable {D : Pieces c₀ α} {k : Fin D.count}

private def indexedCollars (D : Pieces c₀ α) :
    TorusTwoHoledCutIndexedCore.Collars (TorusTwoHoledCutIndexedDouble.pair c₀ α) where
  tube := D.collars.tube
  chart := D.collars.chart
  openTube := D.collars.openTube
  disjointTube := D.collars.disjointTube
  centerTrace := fun i => (D.collars.centerTrace i).trans
    (TorusTwoHoledCutIndexedDouble.pair_trace i).symm

private def indexedCore (D : Pieces c₀ α) :
    TorusTwoHoledCutIndexedCore.Core (indexedCollars D) where
  count := D.count
  piece := D.piece
  side := D.side
  incident := D.incident
  compactCover := D.compactCover
  pieceDisjoint := D.pieceDisjoint
  pieceCompact := D.pieceCompact
  pieceConnected := D.pieceConnected
  sideOpen := D.sideOpen
  sideConnected := D.sideConnected
  sideDisjoint := D.sideDisjoint
  cover := by rw [TorusTwoHoledCutIndexedDouble.pair_union]; exact D.cover
  compress := D.compress
  pieceBoundary := D.pieceBoundary
  sideFrontier := fun i => by
    rw [D.sideFrontier i]
    simp only [TorusTwoHoledCutIndexedDouble.pair_trace]

private theorem facePoint_surjective (T : PieceMesh D k) : Surjective (facePoint T.cells) := by
  intro x
  obtain ⟨q, t, ht⟩ := face_cover_of_dimension_and_corners T.cells T.dimension
    (corners_of_angle_sums T.mesh (fun q => (T.patch q).angle) T.vertexAngle) x
  exact ⟨⟨q, t⟩, ht⟩

private theorem exists_sewn_homeomorph (T : PieceMesh D k) :
    ∃ E : TreeCut T.cells (interiorLabels T.mesh) ≃ₜ D.piece k,
      ∀ z, E z = cutPoint T.cells (interiorLabels T.mesh) z := by
  let F := cutPoint T.cells (interiorLabels T.mesh)
  have hi : Injective F := TorusTwoHoledCutIndexedVertexFibre.cutPoint_injective
    T.cells (facePoint_surjective T) (fun x _ =>
      TorusTwoHoledGeomIndexedCornerChains.indexed_piece_deleted_basis (indexedCore D) k x)
  have hs : Surjective F := by
    intro x
    obtain ⟨p, hp⟩ := facePoint_surjective T x
    exact ⟨Quot.mk _ p, hp⟩
  exact ⟨(Equiv.ofBijective F ⟨hi, hs⟩).toHomeomorphOfContinuousClosed
    F.continuous F.continuous.isClosedMap, fun _ => rfl⟩

/-- The image of the original indexed cuff cycle in the forest sewing. -/
def sewnBank (T : PieceMesh D k) (removed : Finset (Fin T.e))
    (i : Fin (boundaryCount D.incident k)) : Set (ForestZip T.cells removed) :=
  {z | ∃ (j : Fin ((T.mesh.cycle i).length + 1)) (p : Fin T.f × Fin 3) (t : EdgeDomain),
    T.mesh.faceEdge p.1 p.2 = (T.mesh.cycle i).edge j ∧
    Quot.mk (forestIdentification T.cells removed) (cutSide T.cells removed p t) = z}

/-- Sewing the retained edge pairs recovers the compact piece and the
physical bank of each original cycle. -/
theorem exists_sewn_bank_homeomorph (T : PieceMesh D k) {removed : Finset (Fin T.e)}
    (tree : DualTree T.mesh Finset.univ removed) :
    ∃ E : ForestZip T.cells removed ≃ₜ D.piece k,
      ∀ i, E '' sewnBank T removed i =
        (Subtype.val : D.piece k → S.val.carrier) ⁻¹' bank D.collars (T.cuffLabel i).val := by
  obtain ⟨F, hF⟩ := exists_sewn_homeomorph T
  let E := (forestZip_homeomorph T.cells tree).trans F
  have hside (p : Fin T.f × Fin 3) (t : EdgeDomain) :
      E (Quot.mk (forestIdentification T.cells removed) (cutSide T.cells removed p t)) =
        T.cells.edgeMap (T.mesh.faceEdge p.1 p.2) t := by
    change F (forestZip_homeomorph T.cells tree (Quot.mk _ (Quot.mk _ (slotPoint T.cells p t)))) = _
    rw [forestZip_homeomorph_mk, hF, cutPoint_mk, facePoint_slotPoint]
  refine ⟨E, fun i => ?_⟩
  ext x
  constructor
  · rintro ⟨z, ⟨j, p, t, hp, rfl⟩, rfl⟩
    change (E (Quot.mk _ (cutSide T.cells removed p t))).val ∈ bank D.collars (T.cuffLabel i).val
    rw [hside, hp, ← T.cuffTrace i]
    exact mem_iUnion.mpr ⟨j, mem_range_self t⟩
  · intro hx
    change x.val ∈ bank D.collars (T.cuffLabel i).val at hx
    rw [← T.cuffTrace i] at hx
    obtain ⟨j, t, ht⟩ := mem_iUnion.mp hx
    obtain ⟨p, hp⟩ := edge_occurs T.mesh ((T.mesh.cycle i).edge j)
    refine ⟨Quot.mk _ (cutSide T.cells removed p t), ⟨j, p, t, hp, rfl⟩, ?_⟩
    rw [hside, hp]
    exact Subtype.ext ht

end Bolza.PaperSkeleton.BersDraft.HighSystoleGeometryBetaMeshSewing
