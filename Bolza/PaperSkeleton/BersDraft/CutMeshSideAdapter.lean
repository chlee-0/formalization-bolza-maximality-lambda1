/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshSideData
import Bolza.PaperSkeleton.BersDraft.CutMeshEuler
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshSideAdapter

open Set Topology MeasureTheory Model Geodesics
open CutMeshBase CutMeshIncidenceCounts CutMeshSideData CutMeshEuler
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs
open CutTopologyCoreEuler CutTopologySideTriangles CutTopologyTriangleProjection
open scoped BigOperators

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

theorem vertices_count (T : SideMeshData C k K) : Nat.card (K.complex.cell 0) = T.v := by
  rw [Nat.card_congr T.cells.vertexCell.symm, Nat.card_fin]

theorem edges_count (T : SideMeshData C k K) : Nat.card (K.complex.cell 1) = T.e := by
  rw [Nat.card_congr T.cells.edgeCell.symm, Nat.card_fin]

theorem faces_count (T : SideMeshData C k K) : Nat.card (K.complex.cell 2) = T.f := by
  rw [Nat.card_congr T.cells.faceCell.symm, Nat.card_fin]

theorem sideEuler_eq (T : SideMeshData C k K) :
    eulerCount K.complex = (T.v : ℤ) - (T.e : ℤ) + (T.f : ℤ) := by
  rw [eulerCount, vertices_count T, edges_count T, faces_count T]

theorem sideCappedEuler_le_two (T : SideMeshData C k K) :
    eulerCount K.complex + (C.boundaryCount k : ℤ) ≤ 2 := by
  rw [sideEuler_eq T]
  exact capped_euler_le_two T.mesh

theorem sum_vertex_angles (T : SideMeshData C k K) :
    (∑ q, ∑ j, (T.patch q).angle j) =
      2 * Real.pi * (↑((Finset.univ \ boundaryVertices T.mesh).card) : ℝ) +
        Real.pi * (↑(boundaryVertices T.mesh).card : ℝ) := by
  let label (p : Fin T.f × Fin 3) := T.mesh.corner p.1 p.2
  let angle (p : Fin T.f × Fin 3) := (T.patch p.1).angle p.2
  have hsum : (∑ a : Fin T.v, ∑ p ∈ (Finset.univ : Finset (Fin T.f × Fin 3)).filter
        (fun p => label p = a), angle p) = ∑ p, angle p :=
    Finset.sum_fiberwise_of_maps_to (g := label) (fun p _ => Finset.mem_univ (label p)) angle
  rw [Fintype.sum_prod_type] at hsum
  calc
    _ = (∑ a : Fin T.v, ∑ p ∈ (Finset.univ : Finset (Fin T.f × Fin 3)).filter
        (fun p => label p = a), angle p) := hsum.symm
    _ = (∑ a, if a ∈ boundaryVertices T.mesh then Real.pi else 2 * Real.pi) :=
      Finset.sum_congr rfl (fun a _ => T.vertexAngle a)
    _ = _ := by
      rw [sum_boundary_weights, nsmul_eq_mul, nsmul_eq_mul]
      ring

/-- Adapt the realized mesh to the checked native area-defect identity. -/
def toSideTriangleData (T : SideMeshData C k K) : SideTriangleData C k K := by
  let label := finCongr (faces_count T)
  refine {
    interiorVertices := (Finset.univ \ boundaryVertices T.mesh).card
    boundaryVertices := (boundaryVertices T.mesh).card
    interiorEdges := (Finset.univ \ T.mesh.boundaryEdges).card
    boundaryEdges := T.mesh.boundaryEdges.card
    vertices := ?_
    edges := ?_
    edgeIncidences := ?_
    boundaryIncidences := (card_boundaryVertices_eq_card_boundaryEdges T.mesh).symm
    patch := fun q => T.patch (label q)
    faceDisjoint := ?_
    cover := ?_
    starAngles := ?_ }
  · rw [vertices_count T]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (boundaryVertices T.mesh))).symm
  · rw [edges_count T]
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T.mesh.boundaryEdges)).symm
  · rw [faces_count T]
    exact face_slot_count T.mesh
  · intro q r hqr
    exact T.faceDisjoint (label.injective.ne hqr)
  · rw [label.surjective.iUnion_comp (fun q => (T.patch q).face)]
    exact T.cover
  · exact (label.sum_comp (fun q => ∑ j, (T.patch q).angle j)).trans (sum_vertex_angles T)

end Bolza.PaperSkeleton.BersDraft.CutMeshSideAdapter
