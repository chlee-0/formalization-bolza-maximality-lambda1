/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsTriangleCoordinates
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsVertexFibres

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsVertexDensity

open Set Topology
open CutMeshBase CutMeshCellRealization CutMeshEqualityPantsDisk CutMeshEqualityPantsCellStrata
open CutMeshEqualityPantsTriangleCoordinates CutMeshEqualityPantsSewnFibres
open CutMeshEqualityPantsClosedRelation CutMeshEqualityPantsVertexFibres

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private theorem positive_face_avoids_vertices (R : CellRealization K M)
    (q : Fin f) (x : FaceDomain) (hx : x ∈ positiveWeights) :
    facePoint R ⟨q, x⟩ ∉ vertexImages R := by
  rintro ⟨a, ha⟩
  have hvertex : facePoint R ⟨q, x⟩ ∈ K.map 0 (R.vertexCell a) '' Metric.ball 0 1 := by
    rw [← R.vertexOpenCell, ← ha]
    exact mem_singleton _
  have hface := stratum_mem_openCell R (CellStratum.face q x hx)
  let u : CellLabel K := ⟨0, R.vertexCell a⟩
  let w : CellLabel K := ⟨2, R.faceCell q⟩
  have hne : u ≠ w := fun h => Nat.noConfusion (congrArg (fun z : CellLabel K => z.1) h)
  have hd := K.pairwiseDisjoint' (mem_univ u) (mem_univ w) hne
  exact disjoint_left.mp hd hvertex hface

/-- Every sewn point lies in the closure of the part mapping away from the
vertex images. Approach it through the interior of a representing face. -/
theorem preimage_off_vertices_dense (R : CellRealization K M) :
    Dense ((cutPoint R (interiorLabels M)) ⁻¹' (vertexImages R)ᶜ) := by
  intro y
  obtain ⟨⟨q, t⟩, rfl⟩ := Quot.exists_rep y
  let E : FaceDomain → TreeCut R (interiorLabels M) := fun x => sewnClass R ⟨q, x⟩
  have hE : Continuous E := continuous_quot_mk.comp continuous_sigmaMk
  have hsub : E '' positiveWeights ⊆ (cutPoint R (interiorLabels M)) ⁻¹' (vertexImages R)ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    exact positive_face_avoids_vertices R q x hx
  exact closure_mono hsub
    (image_closure_subset_closure_image hE ⟨t, positiveWeights_dense t, rfl⟩)

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsVertexDensity
