/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsHausdorffSewing
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsLocalFibre
import all Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsVertexFibres

open Set Topology Function Convexity Model Geodesics
open CutMeshBase CutMeshCellRealization CutMeshSideData
open CutMeshEqualityPantsDisk CutMeshEqualityPantsSewnFibres CutMeshEqualityPantsCellStrata
open CutMeshEqualityPantsClosedRelation CutMeshEqualityPantsHausdorffSewing
open CutMeshEqualityPantsLocalFibre CutMeshEqualityPantsCoverage
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

def vertexImages (R : CellRealization K M) : Set Y := range R.vertexPoint

theorem vertexImages_finite (R : CellRealization K M) : (vertexImages R).Finite :=
  finite_range _

private theorem corner_image_mem (R : CellRealization K M) {x : FacePoints f}
    (hx : x ∈ corners f) : facePoint R x ∈ vertexImages R := by
  obtain ⟨⟨q, i⟩, rfl⟩ := hx
  exact ⟨M.corner q i, (R.faceVertex q i).symm⟩

theorem injective_off_vertices (R : CellRealization K M) :
    InjOn (cutPoint R (interiorLabels M))
      ((cutPoint R (interiorLabels M)) ⁻¹' (vertexImages R)ᶜ) := by
  intro x hx y _ hxy
  obtain ⟨p, rfl⟩ := Quot.exists_rep x
  obtain ⟨q, rfl⟩ := Quot.exists_rep y
  have he : facePoint R p = facePoint R q := hxy
  rcases facePoint_eq_cases R he with h | h | h
  · exact congrArg (sewnClass R) h
  · exact Quot.sound h
  · exact (hx (corner_image_mem R h.1)).elim

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {P : PieceCW C k}

private theorem vertex_representative_is_corner (T : SideMeshData C k P)
    {x : FacePoints T.f} {z : C.piece k} (hz : z ∈ vertexImages T.cells)
    (he : facePoint T.cells x = z) : x ∈ corners T.f := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨⟨q, i⟩, hi⟩ := corner_occurs T a
  have haq : facePoint T.cells ⟨q, StdSimplex.single i⟩ = T.cells.vertexPoint a :=
    (T.cells.faceVertex q i).trans (congrArg T.cells.vertexPoint hi)
  obtain ⟨l, hl⟩ := exists_cellStratum T.cells x
  have ht := stratum_label_eq T.cells hl (CellStratum.corner q i) (he.trans haq.symm)
  cases hl with
  | corner r j => exact ⟨(r, j), rfl⟩
  | side p t hp =>
    have hd := congrArg (fun l : CellLabel P.complex => l.1) ht
    exact Nat.noConfusion hd
  | face r t hr =>
    have hd := congrArg (fun l : CellLabel P.complex => l.1) ht
    exact Nat.noConfusion hd

theorem finite_vertex_fibre (T : SideMeshData C k P) {z : C.piece k} (hz : z ∈ vertexImages T.cells) :
    ((cutPoint T.cells (interiorLabels T.mesh)) ⁻¹' {z}).Finite := by
  apply ((corners_finite T.f).image (sewnClass T.cells)).subset
  intro y hy
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  change facePoint T.cells p ∈ ({z} : Set (C.piece k)) at hy
  have hp : facePoint T.cells p = z := mem_singleton_iff.mp hy
  exact ⟨p, vertex_representative_is_corner T hz hp, rfl⟩

/-- The remaining inputs to the vertex argument concern the topology
of deleted neighborhoods and density, with the map and fibres fixed. -/
theorem cutPoint_injective_of_deleted_neighborhoods (T : SideMeshData C k P)
    (hdense : Dense ((cutPoint T.cells (interiorLabels T.mesh)) ⁻¹' (vertexImages T.cells)ᶜ))
    (hlocal : ∀ z ∈ vertexImages T.cells, ∀ N : Set (C.piece k), IsOpen N → z ∈ N →
      ∃ W : Set (C.piece k), IsOpen W ∧ z ∈ W ∧ W ⊆ N ∧ IsPreconnected (W \ vertexImages T.cells)) :
    Injective (cutPoint T.cells (interiorLabels T.mesh)) := by
  letI sewnHausdorff : T2Space (TreeCut T.cells (interiorLabels T.mesh)) := fully_sewn_t2 T.cells
  exact injective_of_preconnected_deleted_neighborhoods
    (cutPoint T.cells (interiorLabels T.mesh)).continuous
    (cutPoint_quotient T (interiorLabels T.mesh)).surjective
    (fun _ hz => finite_vertex_fibre T hz) (injective_off_vertices T.cells) hdense hlocal

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsVertexFibres
