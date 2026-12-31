/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedSimplexMaps
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutIndexedSimplexAttach

open Set Metric Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval (edge_positive_or_vertex)
open PaperSkeleton.BersDraft.CutMeshEqualityPantsSimplexSides (face_positive_or_side)
open TorusTwoHoledCutIndexedSimplexData TorusTwoHoledCutIndexedSimplexMaps

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
variable {v e f b : ℕ} {M : SurfaceMesh v e f b}

private theorem vertex_closed_image (F : SimplexData (Y := Y) M) (i : Fin v) :
    cellMap F 0 i '' closedBall 0 1 = {F.vertexPoint i} := by
  ext y
  constructor
  · rintro ⟨u, _, rfl⟩
    exact rfl
  · intro hy
    exact ⟨0, by simp, (mem_singleton_iff.mp hy).symm⟩

/-- Both edge endpoints and whole face sides attach to their given
lower-dimensional geometric labels. -/
theorem cell_boundary (F : SimplexData (Y := Y) M) (d : ℕ) (i : CellIndex v e f d) :
    MapsTo (cellMap F d i) (sphere 0 1)
      (⋃ (m < d) (j : CellIndex v e f m), cellMap F m j '' closedBall 0 1) := by
  rcases d with _ | _ | _ | d
  · simp [sphere_eq_empty_of_subsingleton]
  · intro u hu
    have h := mem_image_of_mem (cellMap F 1 i) hu
    change (edgeCharacteristic F i).map u ∈ (edgeCharacteristic F i).map '' sphere 0 1 at h
    rw [(edgeCharacteristic F i).boundary_image] at h
    obtain ⟨t, ht, he⟩ := h
    rcases edge_positive_or_vertex t with hp | ⟨j, rfl⟩
    · exact (ht hp).elim
    · refine mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨Nat.zero_lt_one,
        mem_iUnion.mpr ⟨F.edgeCorner i j, ?_⟩⟩⟩
      rw [vertex_closed_image F]
      exact mem_singleton_iff.mpr (he.symm.trans (F.edgeVertex i j))
  · intro u hu
    change Fin f at i
    have h := mem_image_of_mem (cellMap F 2 i) hu
    change (faceCharacteristic F i).map u ∈ (faceCharacteristic F i).map '' sphere 0 1 at h
    rw [(faceCharacteristic F i).boundary_image] at h
    obtain ⟨t, ht, he⟩ := h
    rcases face_positive_or_side t with hp | ⟨j, s, rfl⟩
    · exact (ht hp).elim
    · refine mem_iUnion.mpr ⟨1, mem_iUnion.mpr ⟨Nat.lt_succ_self 1,
        mem_iUnion.mpr ⟨M.faceEdge i j, ?_⟩⟩⟩
      change (faceCharacteristic F i).map u ∈ (edgeCharacteristic F (M.faceEdge i j)).map ''
        closedBall 0 1
      rw [(edgeCharacteristic F (M.faceEdge i j)).closed_image]
      exact ⟨F.edgeParameter i j s, (F.faceSide i j s).symm.trans he⟩
  · exact i.elim

theorem cell_cover (F : SimplexData (Y := Y) M) :
    (⋃ (d : ℕ) (i : CellIndex v e f d), cellMap F d i '' closedBall 0 1) = univ := by
  apply eq_univ_iff_forall.mpr
  intro y
  have hy : y ∈ ⋃ q, range (F.faceMap q) := by
    rw [F.coverClosed]
    exact mem_univ y
  obtain ⟨q, hq⟩ := mem_iUnion.mp hy
  refine mem_iUnion.mpr ⟨2, mem_iUnion.mpr ⟨q, ?_⟩⟩
  change y ∈ (faceCharacteristic F q).map '' closedBall 0 1
  rwa [(faceCharacteristic F q).closed_image]

end Bolza.TorusTwoHoledCutIndexedSimplexAttach
