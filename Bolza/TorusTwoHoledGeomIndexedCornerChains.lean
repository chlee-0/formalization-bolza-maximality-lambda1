/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledGeomIndexedDeletedBasis
public import Bolza.TorusTwoHoledCutIndexedVertexFibre
public import Bolza.TorusTwoHoledCutIndexedMesh
import Bolza.TorusSideHandleFaceCover

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledGeomIndexedCornerChains

open Set Topology Function Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSewnFibres (interiorLabels)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh TorusTwoHoledCutIndexedVertexFibre
open TorusTwoHoledGeomIndexedDeletedBasis TorusSideHandleFaceCover

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}

private theorem piece_subset (D : Core A) (k : Fin D.count) : D.piece k ⊆ truncatedCore A := by
  intro x hx
  rw [← D.compactCover]
  exact mem_iUnion.mpr ⟨k,hx⟩

private def pieceInCore (D : Core A) (k : Fin D.count) (z : D.piece k) : truncatedCore A :=
  ⟨z.val, piece_subset D k z.property⟩

private theorem pieceInCore_open (D : Core A) (k : Fin D.count) :
    IsOpenEmbedding (pieceInCore D k) := by
  refine ⟨(IsEmbedding.of_comp_iff (g := (Subtype.val : truncatedCore A → X.carrier))
    IsEmbedding.subtypeVal).mp IsEmbedding.subtypeVal, ?_⟩
  let B := ⋃ j : {j : Fin D.count // j ≠ k}, D.piece j.val
  have hB : IsClosed B := isClosed_iUnion_of_finite fun j => (D.pieceCompact j.val).isClosed
  have he : range (pieceInCore D k) = (Subtype.val : truncatedCore A → X.carrier) ⁻¹' Bᶜ := by
    ext z
    constructor
    · rintro ⟨p,rfl⟩ hp
      obtain ⟨j,hj⟩ := mem_iUnion.mp hp
      exact disjoint_left.mp (D.pieceDisjoint j.property) hj p.property
    · intro hz
      have h : z.val ∈ ⋃ j, D.piece j := D.compactCover.symm ▸ z.property
      obtain ⟨j,hj⟩ := mem_iUnion.mp h
      by_cases he : j = k
      · subst j
        exact ⟨⟨z.val,hj⟩, Subtype.ext rfl⟩
      · exact (hz (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)).elim
  rw [he]
  exact hB.isOpen_compl.preimage continuous_subtypeVal

theorem indexed_piece_deleted_basis (D : Core A) (k : Fin D.count) (z : D.piece k) :
    DeletedBasisAt z :=
  of_openEmbedding (pieceInCore_open D k) (indexed_core_deleted_basis A (pieceInCore D k z))

/-- The compact indexed piece is covered by its closed simplex maps.
The dimension and positive vertex angle sums supply the lower cell incidences. -/
theorem indexed_facePoint_surjective {D : Core A} {k : Fin D.count} (T : RealizedPiece D k) :
    Surjective (facePoint T.cells) := by
  intro z
  obtain ⟨q,s,he⟩ := face_cover_of_dimension_and_corners T.cells T.dimension
    (corners_of_angle_sums T.mesh (fun q => (T.patch q).angle) T.vertexAngle) z
  exact ⟨⟨q,s⟩,he⟩

/-- The open interior-edge gluings already identify all corner germs at
each vertex of the actual compact indexed piece. -/
theorem indexed_corner_chain {D : Core A} {k : Fin D.count} (T : RealizedPiece D k)
    (q r : Fin T.f) (i j : Fin 3) (he : T.mesh.corner q i = T.mesh.corner r j) :
    Relation.EqvGen (sideIdentification T.cells (interiorLabels T.mesh))
      ⟨q, StdSimplex.single i⟩ ⟨r, StdSimplex.single j⟩ :=
  corner_chain T.cells (indexed_facePoint_surjective T)
    (fun z _ => indexed_piece_deleted_basis D k z) q r i j he

end Bolza.TorusTwoHoledGeomIndexedCornerChains
