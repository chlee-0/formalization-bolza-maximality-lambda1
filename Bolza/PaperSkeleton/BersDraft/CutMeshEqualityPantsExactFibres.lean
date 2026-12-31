/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsVertexDensity
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoreDeleted
public import Mathlib.Logic.Relation

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsExactFibres

open Set Function Topology Convexity Model Geodesics
open CutMeshCellRealization CutMeshSideData CutMeshEqualityPantsDisk CutMeshEqualityPantsSewnFibres
open CutMeshEqualityPantsVertexDensity CutMeshEqualityPantsVertexFibres CutMeshEqualityPantsCoreDeleted
open CutMeshEqualityPantsDeletedBasis
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {P : PieceCW C k}

/-- The complete interior-side sewing has exactly the fibres of the
given realization, including at the vertices. -/
theorem fully_sewn_injective (T : SideMeshData C k P) :
    Injective (cutPoint T.cells (interiorLabels T.mesh)) := by
  apply cutPoint_injective_of_deleted_neighborhoods T (preimage_off_vertices_dense T.cells)
  intro x hx N hN hxN
  exact (piece_deleted_basis C k x).finite_exceptional (vertexImages_finite T.cells) hx N hN hxN

theorem sewn_corner_eq (T : SideMeshData C k P) (q r : Fin T.f) (i j : Fin 3)
    (he : T.mesh.corner q i = T.mesh.corner r j) :
    Quot.mk (sideIdentification T.cells (interiorLabels T.mesh)) ⟨q, StdSimplex.single i⟩ =
      Quot.mk (sideIdentification T.cells (interiorLabels T.mesh)) ⟨r, StdSimplex.single j⟩ := by
  apply fully_sewn_injective T
  rw [cutPoint_mk, cutPoint_mk]
  change T.cells.faceMap q (StdSimplex.single i) = T.cells.faceMap r (StdSimplex.single j)
  rw [T.cells.faceVertex, T.cells.faceVertex, he]

/-- Equal realized vertex labels are connected by the equivalence closure
of the actual interior-side endpoint identifications. -/
theorem sewn_corner_chain (T : SideMeshData C k P) (q r : Fin T.f) (i j : Fin 3)
    (he : T.mesh.corner q i = T.mesh.corner r j) :
    Relation.EqvGen (sideIdentification T.cells (interiorLabels T.mesh))
      ⟨q, StdSimplex.single i⟩ ⟨r, StdSimplex.single j⟩ :=
  Quot.eqvGen_exact (sewn_corner_eq T q r i j he)

theorem exists_fully_sewn_homeomorph (T : SideMeshData C k P) :
    ∃ E : TreeCut T.cells (interiorLabels T.mesh) ≃ₜ C.piece k,
      ∀ z, E z = cutPoint T.cells (interiorLabels T.mesh) z :=
  exists_fully_sewn_homeomorph_of_corner_fibres T (sewn_corner_eq T)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsExactFibres
