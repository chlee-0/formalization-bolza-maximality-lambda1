/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedMesh
import Bolza.TorusSideHandleFaceCover
import all Bolza.TorusSideHandleEdgeCells
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleFaceOpenness

open Set Topology Convexity
open PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides (face_positive_or_side)
open PaperSkeleton.BersDraft.CutTopologyTriangleProjection
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleEdgeCells TorusSideHandleFaceCover

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private theorem face_mem_open_cell (R : CellRealization K M) (q : Fin f) {t : FaceDomain}
    (ht : t ∈ positiveWeights) : R.faceMap q t ∈ K.map 2 (R.faceCell q) '' Metric.ball 0 1 := by
  rw [← R.faceOpenCell]
  exact ⟨t, ht, rfl⟩

private theorem positive_face_ne_edge (R : CellRealization K M) (q : Fin f) {t : FaceDomain}
    (ht : t ∈ positiveWeights) (a : Fin e) (s : EdgeDomain) : R.faceMap q t ≠ R.edgeMap a s := by
  intro he
  rcases edge_positive_or_vertex s with hs | ⟨i, rfl⟩
  · have hl := open_cell_labels_eq (l := ⟨2, R.faceCell q⟩) (m := ⟨1, R.edgeCell a⟩)
      (face_mem_open_cell R q ht) (he.symm ▸ edge_mem_open_cell R a hs)
    exact (by decide +kernel : (2 : ℕ) ≠ 1) (congrArg Sigma.fst hl)
  · rw [R.edgeVertex] at he
    have hl := open_cell_labels_eq (l := ⟨2, R.faceCell q⟩) (m := ⟨0, R.vertexCell (R.edgeCorner a i)⟩)
      (face_mem_open_cell R q ht) (he.symm ▸ vertex_mem_open_cell R (R.edgeCorner a i))
    exact (by decide +kernel : (2 : ℕ) ≠ 0) (congrArg Sigma.fst hl)

private theorem positive_face_ne_other (R : CellRealization K M) {q r : Fin f} (hqr : q ≠ r)
    {t : FaceDomain} (ht : t ∈ positiveWeights) (s : FaceDomain) : R.faceMap q t ≠ R.faceMap r s := by
  intro he
  rcases face_positive_or_side s with hs | ⟨i, u, rfl⟩
  · have hl := open_cell_labels_eq (l := ⟨2, R.faceCell q⟩) (m := ⟨2, R.faceCell r⟩)
      (face_mem_open_cell R q ht) (he.symm ▸ face_mem_open_cell R r hs)
    exact hqr (R.faceCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp hl).2))
  · rw [R.faceSide] at he
    exact positive_face_ne_edge R q ht _ _ he

private theorem face_image_eq_compl (R : CellRealization K M)
    (hcover : ∀ z : Y, ∃ q t, R.faceMap q t = z) (q : Fin f) :
    R.faceMap q '' positiveWeights =
      ((⋃ r : {r : Fin f // r ≠ q}, range (R.faceMap r.val)) ∪ ⋃ a, range (R.edgeMap a))ᶜ := by
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩ (h | h)
    · obtain ⟨r, s, hs⟩ := mem_iUnion.mp h
      exact positive_face_ne_other R r.property.symm ht s hs.symm
    · obtain ⟨a, s, hs⟩ := mem_iUnion.mp h
      exact positive_face_ne_edge R q ht a s hs.symm
  · intro h
    obtain ⟨r, t, rfl⟩ := hcover z
    have hr : r = q := by
      by_contra hne
      exact h (Or.inl (mem_iUnion.mpr ⟨⟨r, hne⟩, mem_range_self t⟩))
    subst r
    rcases face_positive_or_side t with ht | ⟨i, s, rfl⟩
    · exact ⟨t, ht, rfl⟩
    · have he : R.faceMap q (StdSimplex.map (sideCorner i) s) ∈ range (R.edgeMap (M.faceEdge q i)) :=
        ⟨R.edgeParameter q i s, (R.faceSide q i s).symm⟩
      exact (h (Or.inr (mem_iUnion.mpr ⟨M.faceEdge q i, he⟩))).elim

/-- The realized open faces of the indexed mesh are open subsets of
the compact piece. Each is the complement of the finitely many closed
edges and the other closed faces. -/
theorem isOpen_face_image {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}
    {A : Collars c} {D : Core A} {k : Fin D.count} (T : RealizedPiece D k) (q : Fin T.f) :
    IsOpen (T.cells.faceMap q '' positiveWeights) := by
  have hcorner := corners_of_angle_sums T.mesh (fun r => (T.patch r).angle) T.vertexAngle
  rw [face_image_eq_compl T.cells (face_cover_of_dimension_and_corners T.cells T.dimension hcorner) q]
  exact ((isClosed_iUnion_of_finite (fun r : {r : Fin T.f // r ≠ q} =>
    (isCompact_range (T.cells.faceMap r.val).continuous).isClosed)).union
    (isClosed_iUnion_of_finite (fun a : Fin T.e => (isCompact_range (T.cells.edgeMap a).continuous).isClosed))).isOpen_compl

/-- Positive face parameters avoid the bank frontier, which is
covered by closed labelled edges. -/
theorem positive_face_mem_interior {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}
    {A : Collars c} {D : Core A} {k : Fin D.count} (T : RealizedPiece D k) (q : Fin T.f)
    {t : FaceDomain} (ht : t ∈ positiveWeights) : (T.cells.faceMap q t).val ∈ interior (D.piece k) := by
  by_contra hn
  have hfront : frontier (D.piece k) = ⋃ j : {j : Fin n × Bool // D.incident j = k}, bank A j.val := by
    rw [frontier, (D.pieceCompact k).isClosed.closure_eq, D.pieceBoundary]
  have hcover := frontier_cover_of_labelled_banks T.cells
    (fun j : {j : Fin n × Bool // D.incident j = k} => bank A j.val) T.cuffLabel hfront T.cuffTrace
  have hz : (T.cells.faceMap q t).val ∈ frontier (D.piece k) :=
    ⟨subset_closure (T.cells.faceMap q t).property, hn⟩
  obtain ⟨a, _, s, he⟩ := hcover _ hz
  exact positive_face_ne_edge T.cells q ht a s (Subtype.ext he.symm)

end Bolza.TorusSideHandleFaceOpenness
