/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata

open Set Topology Convexity
open CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk
open CutMeshEqualityPantsSimplexSides CutMeshEqualityPantsEdgeInterval

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

abbrev CellLabel (K : CWComplex (univ : Set Y)) := Σ n, K.cell n

/-- A representative, with its open CW cell determined by the barycentric
stratum and the edge reparameterization from the realization. -/
inductive CellStratum (R : CellRealization K M) : FacePoints f → CellLabel K → Prop
  | corner (q : Fin f) (i : Fin 3) :
      CellStratum R ⟨q, StdSimplex.single i⟩ ⟨0, R.vertexCell (M.corner q i)⟩
  | side (p : Fin f × Fin 3) (t : EdgeDomain) (ht : t ∈ positiveWeights) :
      CellStratum R (slotPoint R p t) ⟨1, R.edgeCell (M.faceEdge p.1 p.2)⟩
  | face (q : Fin f) (t : FaceDomain) (ht : t ∈ positiveWeights) :
      CellStratum R ⟨q, t⟩ ⟨2, R.faceCell q⟩

private theorem slotPoint_vertex (R : CellRealization K M) (p : Fin f × Fin 3) (j : Fin 2) :
    ∃ i : Fin 3, slotPoint R p (StdSimplex.single j) = ⟨p.1, StdSimplex.single i⟩ := by
  obtain ⟨k, hk⟩ := edge_homeomorph_vertex (R.edgeParameter p.1 p.2).symm j
  refine ⟨sideCorner p.2 k, ?_⟩
  unfold slotPoint
  rw [hk, StdSimplex.map_single]

theorem exists_cellStratum (R : CellRealization K M) (x : FacePoints f) :
    ∃ l : CellLabel K, CellStratum R x l := by
  rcases x with ⟨q, t⟩
  rcases face_positive_or_side t with ht | ⟨i, s, rfl⟩
  · exact ⟨_, CellStratum.face q t ht⟩
  · let u := R.edgeParameter q i s
    have he : (⟨q, StdSimplex.map (sideCorner i) s⟩ : FacePoints f) =
        slotPoint R (q, i) u := by
      unfold slotPoint
      dsimp only [u]
      rw [Homeomorph.symm_apply_apply]
    rw [he]
    rcases edge_positive_or_vertex u with hu | ⟨j, hj⟩
    · exact ⟨_, CellStratum.side (q, i) u hu⟩
    · rw [hj]
      obtain ⟨k, hk⟩ := slotPoint_vertex R (q, i) j
      rw [hk]
      exact ⟨_, CellStratum.corner q k⟩

theorem stratum_mem_openCell (R : CellRealization K M) {x : FacePoints f}
    {l : CellLabel K} (h : CellStratum R x l) :
    facePoint R x ∈ K.map l.1 l.2 '' Metric.ball 0 1 := by
  cases h with
  | corner q i =>
    change R.faceMap q (StdSimplex.single i) ∈ _
    rw [R.faceVertex, ← R.vertexOpenCell]
    exact mem_singleton _
  | side p t ht =>
    rw [facePoint_slotPoint, ← R.edgeOpenCell]
    exact ⟨t, ht, rfl⟩
  | face q t ht =>
    rw [← R.faceOpenCell]
    exact ⟨t, ht, rfl⟩

theorem stratum_label_eq (R : CellRealization K M) {x y : FacePoints f}
    {l m : CellLabel K} (hx : CellStratum R x l) (hy : CellStratum R y m)
    (hxy : facePoint R x = facePoint R y) : l = m := by
  by_contra hne
  have hd := K.pairwiseDisjoint' (mem_univ l) (mem_univ m) hne
  exact (Set.disjoint_left.mp hd) (stratum_mem_openCell R hx)
    (hxy.symm ▸ stratum_mem_openCell R hy)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata
