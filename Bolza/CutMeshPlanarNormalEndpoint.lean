/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalEndpoint

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk PaperSkeleton.BersDraft.CutMeshEqualityPantsZip
open PaperSkeleton.BersDraft.CutMeshEqualityPantsCellStrata PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshEqualityPantsForest

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b} {removed : Finset (Fin e)}

/-- An endpoint of a surviving slot, labelled using the orientation of
the common realized edge. -/
abbrev RimEnd (M : SurfaceMesh v e f b) (removed : Finset (Fin e)) :=
  {p : Fin f × Fin 3 // M.faceEdge p.1 p.2 ∉ removed} × Fin 2

def endLabel (x : RimEnd M removed) : Fin e :=
  M.faceEdge x.1.val.1 x.1.val.2

def endPoint (R : CellRealization K M) (x : RimEnd M removed) : TreeCut R removed :=
  cutSide R removed x.1.val (StdSimplex.single x.2)

def endVertex (R : CellRealization K M) (x : RimEnd M removed) : Fin v :=
  R.edgeCorner (endLabel x) x.2

def endpointStep (R : CellRealization K M) (x y : RimEnd M removed) : Prop :=
  endPoint R x = endPoint R y ∨
    (endLabel x ∈ forestEdges M removed ∧ endLabel x = endLabel y ∧ x.2 = y.2)

theorem endPoint_value (R : CellRealization K M) (x : RimEnd M removed) :
    cutPoint R removed (endPoint R x) = R.vertexPoint (endVertex R x) := by
  change cutPoint R removed (cutSide R removed x.1.val (StdSimplex.single x.2)) =
    R.vertexPoint (R.edgeCorner (endLabel x) x.2)
  rw [cutPoint_cutSide, R.edgeVertex] <;> rfl

theorem realized_vertex_injective (R : CellRealization K M) : Function.Injective R.vertexPoint := by
  intro u w h
  by_contra hne
  have hcell : (⟨0, R.vertexCell u⟩ : CellLabel K) ≠ ⟨0, R.vertexCell w⟩ :=
    fun he => hne (R.vertexCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2))
  have hd := K.pairwiseDisjoint' (mem_univ _) (mem_univ _) hcell
  have hu : R.vertexPoint u ∈ K.map 0 (R.vertexCell u) '' Metric.ball 0 1 := by
    rw [← R.vertexOpenCell]
    exact mem_singleton _
  have hw : R.vertexPoint w ∈ K.map 0 (R.vertexCell w) '' Metric.ball 0 1 := by
    rw [← R.vertexOpenCell]
    exact mem_singleton _
  exact (Set.disjoint_left.mp hd) hu (h.symm ▸ hw)

theorem parameter_is_endpoint_of_vertex (R : CellRealization K M) {a : Fin e}
    {t : EdgeDomain} {u : Fin v} (h : R.edgeMap a t = R.vertexPoint u) :
    ∃ j : Fin 2, t = StdSimplex.single j := by
  rcases edge_positive_or_vertex t with ht | ht
  · have he : (⟨1, R.edgeCell a⟩ : CellLabel K) ≠ ⟨0, R.vertexCell u⟩ := by
      intro he
      exact Nat.noConfusion (congrArg (fun l : CellLabel K => l.1) he)
    have hd := K.pairwiseDisjoint' (mem_univ _) (mem_univ _) he
    have ha : R.edgeMap a t ∈ K.map 1 (R.edgeCell a) '' Metric.ball 0 1 := by
      rw [← R.edgeOpenCell]
      exact ⟨t, ht, rfl⟩
    have hu : R.vertexPoint u ∈ K.map 0 (R.vertexCell u) '' Metric.ball 0 1 := by
      rw [← R.vertexOpenCell]
      exact mem_singleton _
    exact ((Set.disjoint_left.mp hd) ha (h.symm ▸ hu)).elim
  · exact ht

theorem endpointStep_vertex_eq (R : CellRealization K M) {x y : RimEnd M removed}
    (h : endpointStep R x y) : endVertex R x = endVertex R y := by
  rcases h with he | ⟨_, hl, hj⟩
  · apply realized_vertex_injective R
    rw [← endPoint_value R x, ← endPoint_value R y, he]
  · change R.edgeCorner (endLabel x) x.2 = R.edgeCorner (endLabel y) y.2
    rw [hl, hj]

end Bolza.CutMeshPlanarNormalEndpoint
