/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsVertexDensity
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedVertexFibre

open Set Topology Function Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata
open PaperSkeleton.BersDraft.CutMeshEqualityPantsClosedRelation
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSewnFibres
open PaperSkeleton.BersDraft.CutMeshEqualityPantsVertexFibres
open PaperSkeleton.BersDraft.CutMeshEqualityPantsVertexDensity
open PaperSkeleton.BersDraft.CutMeshEqualityPantsHausdorffSewing
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDeletedBasis
open PaperSkeleton.BersDraft.CutMeshEqualityPantsLocalFibre

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private theorem corner_of_vertex_image (R : CellRealization K M)
    {p : FacePoints f} (h : facePoint R p ∈ vertexImages R) : p ∈ corners f := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨l, hl⟩ := exists_cellStratum R p
  let z : CellLabel K := ⟨0, R.vertexCell a⟩
  have hz : facePoint R p ∈ K.map z.1 z.2 '' Metric.ball 0 1 := by
    change facePoint R p ∈ K.map 0 (R.vertexCell a) '' Metric.ball 0 1
    rw [← R.vertexOpenCell, ← ha]
    exact mem_singleton _
  have he : l = z := by
    by_contra hn
    exact Set.disjoint_left.mp (K.pairwiseDisjoint' (mem_univ l) (mem_univ z) hn)
      (stratum_mem_openCell R hl) hz
  have hdim : l.1 = 0 := congrArg (fun m : CellLabel K => m.1) he
  cases hl with
  | corner q i => exact ⟨(q, i), rfl⟩
  | side p t ht => exact Nat.noConfusion hdim
  | face q t ht => exact Nat.noConfusion hdim

theorem finite_vertex_fibre (R : CellRealization K M) {z : Y} (hz : z ∈ vertexImages R) :
    ((cutPoint R (interiorLabels M)) ⁻¹' {z}).Finite := by
  apply ((corners_finite f).image (sewnClass R)).subset
  intro y hy
  obtain ⟨p, rfl⟩ := Quot.exists_rep y
  change facePoint R p ∈ ({z} : Set Y) at hy
  have he := mem_singleton_iff.mp hy
  exact ⟨p, corner_of_vertex_image R (he.symm ▸ hz), rfl⟩

/-- Interior-edge sewing joins all corners at a vertex whenever its
deleted neighborhoods in the actual piece are preconnected. -/
theorem cutPoint_injective (R : CellRealization K M)
    (hcover : Surjective (facePoint R)) (hlocal : ∀ z ∈ vertexImages R, DeletedBasisAt z) :
    Injective (cutPoint R (interiorLabels M)) := by
  letI sewnHausdorff : T2Space (TreeCut R (interiorLabels M)) := fully_sewn_t2 R
  have honto : Surjective (cutPoint R (interiorLabels M)) := by
    intro z
    obtain ⟨p, hp⟩ := hcover z
    exact ⟨Quot.mk _ p, (cutPoint_mk R _ p).trans hp⟩
  exact injective_of_preconnected_deleted_neighborhoods
    (cutPoint R (interiorLabels M)).continuous honto
    (fun _ hz => finite_vertex_fibre R hz) (injective_off_vertices R)
    (preimage_off_vertices_dense R)
    (fun z hz => (hlocal z hz).finite_exceptional (vertexImages_finite R) hz)

theorem corner_chain (R : CellRealization K M)
    (hcover : Surjective (facePoint R)) (hlocal : ∀ z ∈ vertexImages R, DeletedBasisAt z)
    (q r : Fin f) (i j : Fin 3) (he : M.corner q i = M.corner r j) :
    Relation.EqvGen (sideIdentification R (interiorLabels M))
      ⟨q, StdSimplex.single i⟩ ⟨r, StdSimplex.single j⟩ := by
  apply Quot.eqvGen_exact
  apply cutPoint_injective R hcover hlocal
  rw [cutPoint_mk, cutPoint_mk]
  change R.faceMap q (StdSimplex.single i) = R.faceMap r (StdSimplex.single j)
  rw [R.faceVertex, R.faceVertex, he]

end Bolza.TorusTwoHoledCutIndexedVertexFibre
