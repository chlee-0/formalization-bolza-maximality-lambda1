/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.CutMeshPlanarNormalCuffIndex
public import Bolza.PaperSkeleton.BersDraft.CutMeshPrimal

@[expose] public section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCuffVertexClasses

open Set
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshPrimal
open CutMeshPlanarNormalCuffIndex

variable {v e f b : ℕ}

/-- Collapse each labelled cuff in the retained graph to one class. An
interior vertex forms its own class. -/
def CuffVertexClass (M : SurfaceMesh v e f b) (u w : Fin v) : Prop :=
  u = w ∨ ∃ i : Fin b, u ∈ range (M.cycle i).vertex ∧ w ∈ range (M.cycle i).vertex

private theorem cuffVertexClass_trans (M : SurfaceMesh v e f b) {u w z : Fin v}
    (h : CuffVertexClass M u w) (h' : CuffVertexClass M w z) : CuffVertexClass M u z := by
  rcases h with rfl | ⟨i, hui, hwi⟩
  · exact h'
  rcases h' with rfl | ⟨j, hwj, hzj⟩
  · exact Or.inr ⟨i, hui, hwi⟩
  have hij : i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (M.cycleVertices hn) hwi hwj
  subst j
  exact Or.inr ⟨i, hui, hzj⟩

theorem endpoints_of_cuff_edge (M : SurfaceMesh v e f b) {a : Fin e}
    {u w : Fin v} (he : M.ends a = s(u, w)) {i : Fin b} {j : Fin ((M.cycle i).length + 1)}
    (hij : (M.cycle i).edge j = a) :
    u ∈ range (M.cycle i).vertex ∧ w ∈ range (M.cycle i).vertex := by
  have hs : M.ends ((M.cycle i).edge j) =
      s((M.cycle i).vertex j, (M.cycle i).vertex ((finRotate ((M.cycle i).length + 1)) j)) :=
    cuffIndexEdge_ends M ⟨i, j⟩
  rw [hij, he] at hs
  rcases Sym2.eq_iff.mp hs with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · exact ⟨⟨_, hu.symm⟩, ⟨_, hw.symm⟩⟩
  · exact ⟨⟨_, hu.symm⟩, ⟨_, hw.symm⟩⟩

private theorem from_first_cuff_vertex (M : SurfaceMesh v e f b) (i : Fin b)
    (j : Fin ((M.cycle i).length + 1)) :
    (primal M.ends M.boundaryEdges).Reachable ((M.cycle i).vertex 0) ((M.cycle i).vertex j) := by
  induction j using Fin.induction with
  | zero => exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    exact ih.trans (reachable_of_label ((M.boundaryCover _).mpr ⟨i, k.castSucc, rfl⟩) ((M.cycle i).along k))

theorem boundary_reachable_iff_cuff_vertex_class (M : SurfaceMesh v e f b) (u w : Fin v) :
    (primal M.ends M.boundaryEdges).Reachable u w ↔ CuffVertexClass M u w := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl rfl
    | cons h _ ih =>
      obtain ⟨⟨a, ha, he⟩, _⟩ := primal_adj.mp h
      obtain ⟨i, j, hij⟩ := (M.boundaryCover a).mp ha
      obtain ⟨hu, hw⟩ := endpoints_of_cuff_edge M he hij
      exact cuffVertexClass_trans M (Or.inr ⟨i, hu, hw⟩) ih
  · rintro (rfl | ⟨i, ⟨j, rfl⟩, ⟨k, rfl⟩⟩)
    · exact SimpleGraph.Reachable.refl _
    · exact (from_first_cuff_vertex M i j).symm.trans (from_first_cuff_vertex M i k)

theorem vertices_on_distinct_cuffs_not_same_class (M : SurfaceMesh v e f b) {i j : Fin b}
    (hij : i ≠ j) {u w : Fin v} (hu : u ∈ range (M.cycle i).vertex)
    (hw : w ∈ range (M.cycle j).vertex) : ¬ CuffVertexClass M u w := by
  rintro (rfl | ⟨k, hu', hw'⟩)
  · exact Set.disjoint_left.mp (M.cycleVertices hij) hu hw
  · have hik : i = k := by
      by_contra hn
      exact Set.disjoint_left.mp (M.cycleVertices hn) hu hu'
    subst k
    exact Set.disjoint_left.mp (M.cycleVertices hij) hw' hw

end Bolza.CutMeshPlanarNormalCuffVertexClasses
