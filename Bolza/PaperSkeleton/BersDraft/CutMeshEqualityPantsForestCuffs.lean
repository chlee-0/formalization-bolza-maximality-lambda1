/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsExactFibres
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
public import Bolza.PaperSkeleton.BersDraft.CutTopologyTruncation
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestCuffs

open Set Topology Function Model Geodesics
open CutMeshBase CutMeshCellRealization CutMeshSideData CutMeshDualTree
open CutMeshEqualityPantsDisk CutMeshEqualityPantsSewnFibres CutMeshEqualityPantsZip
open CutMeshEqualityPantsExactFibres CutMeshEqualityPantsCoverage
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs CutTopologyTruncation

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

def zippedSide (T : SideMeshData C k K) (removed : Finset (Fin T.e))
    (p : Fin T.f × Fin 3) (t : EdgeDomain) : ForestZip T.cells removed :=
  Quot.mk (forestIdentification T.cells removed) (cutSide T.cells removed p t)

/-- In the forest sewing keep the actual labelled cycle, with all its
edge occurrences in the chosen cut and their original parameters. -/
def zippedCuff (T : SideMeshData C k K) (removed : Finset (Fin T.e))
    (i : Fin (C.boundaryCount k)) : Set (ForestZip T.cells removed) :=
  {z | ∃ (j : Fin ((T.mesh.cycle i).length + 1)) (p : Fin T.f × Fin 3) (t : EdgeDomain),
    T.mesh.faceEdge p.1 p.2 = (T.mesh.cycle i).edge j ∧ zippedSide T removed p t = z}

private theorem cuff_image_of_side_values (T : SideMeshData C k K) (removed : Finset (Fin T.e))
    (E : ForestZip T.cells removed → C.piece k)
    (he : ∀ p t, E (zippedSide T removed p t) = T.cells.edgeMap (T.mesh.faceEdge p.1 p.2) t)
    (i : Fin (C.boundaryCount k)) :
    E '' zippedCuff T removed i = (Subtype.val : C.piece k → X.carrier) ⁻¹'
      boundary A (T.cuffLabel i).val := by
  ext x
  constructor
  · rintro ⟨z, ⟨j, p, t, hp, rfl⟩, rfl⟩
    change (E (zippedSide T removed p t)).val ∈ boundary A (T.cuffLabel i).val
    rw [he, hp, ← T.cuffTrace i]
    exact mem_iUnion.mpr ⟨j, mem_range_self t⟩
  · intro hx
    change x.val ∈ boundary A (T.cuffLabel i).val at hx
    rw [← T.cuffTrace i] at hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    obtain ⟨t, ht⟩ := hj
    obtain ⟨p, hp⟩ := edge_occurs T ((T.mesh.cycle i).edge j)
    refine ⟨zippedSide T removed p t, ⟨j, p, t, hp, rfl⟩, ?_⟩
    rw [he, hp]
    exact Subtype.ext ht

/-- The forest sewing recovers the realized compact component and carries
each unpaired mesh cycle to its own signed cuff. -/
theorem exists_forest_cuff_homeomorph (T : SideMeshData C k K) {removed : Finset (Fin T.e)}
    (D : DualTree T.mesh Finset.univ removed) :
    ∃ E : ForestZip T.cells removed ≃ₜ C.piece k,
      ∀ i, E '' zippedCuff T removed i = (Subtype.val : C.piece k → X.carrier) ⁻¹'
        boundary A (T.cuffLabel i).val := by
  obtain ⟨G, hG⟩ := exists_fully_sewn_homeomorph T
  let E := (forestZip_homeomorph T.cells D).trans G
  refine ⟨E, fun i => cuff_image_of_side_values T removed E ?_ i⟩
  intro p t
  change G ((forestZip_homeomorph T.cells D)
    (Quot.mk (forestIdentification T.cells removed) (Quot.mk _ (slotPoint T.cells p t)))) =
      T.cells.edgeMap (T.mesh.faceEdge p.1 p.2) t
  rw [forestZip_homeomorph_mk, hG, cutPoint_mk, facePoint_slotPoint]

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsForestCuffs
