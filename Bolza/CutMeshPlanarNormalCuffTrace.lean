/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestCuffs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCuffTrace

open Set PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshSideData PaperSkeleton.BersDraft.CutMeshDualTree
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForestCuffs
open PaperSkeleton.BersDraft.CutTopologyCuffCylinder PaperSkeleton.BersDraft.CutTopologyCutCore
open PaperSkeleton.BersDraft.CutTopologyCWInputs

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

/-- The labelled cuff on the tree-cut disk consists of the actual
occurrences of its boundary labels. -/
def cutCuff (T : SideMeshData C k K) (removed : Finset (Fin T.e))
    (i : Fin (C.boundaryCount k)) : Set (TreeCut T.cells removed) :=
  {x | ∃ (j : Fin ((T.mesh.cycle i).length + 1)) (p : Fin T.f × Fin 3) (t : EdgeDomain),
    T.mesh.faceEdge p.1 p.2 = (T.mesh.cycle i).edge j ∧ cutSide T.cells removed p t = x}

theorem image_cutCuff (T : SideMeshData C k K) (removed : Finset (Fin T.e))
    (i : Fin (C.boundaryCount k)) :
    Quot.mk (forestIdentification T.cells removed) '' cutCuff T removed i =
      zippedCuff T removed i := by
  ext z
  constructor
  · rintro ⟨x, ⟨j, p, t, hp, rfl⟩, rfl⟩
    exact ⟨j, p, t, hp, rfl⟩
  · rintro ⟨j, p, t, hp, rfl⟩
    exact ⟨cutSide T.cells removed p t, ⟨j, p, t, hp, rfl⟩, rfl⟩

theorem cutCuff_outside_removed (T : SideMeshData C k K) {removed : Finset (Fin T.e)}
    (D : DualTree T.mesh Finset.univ removed) (i : Fin (C.boundaryCount k)) {p : Fin T.f × Fin 3}
    {j : Fin ((T.mesh.cycle i).length + 1)}
    (hp : T.mesh.faceEdge p.1 p.2 = (T.mesh.cycle i).edge j) :
    T.mesh.faceEdge p.1 p.2 ∉ removed := by
  intro h
  exact D.not_boundary _ h ((T.mesh.boundaryCover _).mpr ⟨i, j, hp.symm⟩)

end Bolza.CutMeshPlanarNormalCuffTrace
