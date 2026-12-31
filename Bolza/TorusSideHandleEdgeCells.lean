/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleEdgeCells

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private theorem open_cell_labels_eq {l m : Σ n, K.cell n} {x : Y}
    (hl : x ∈ K.map l.1 l.2 '' Metric.ball 0 1)
    (hm : x ∈ K.map m.1 m.2 '' Metric.ball 0 1) : l = m := by
  by_contra hne
  exact Set.disjoint_left.mp (K.pairwiseDisjoint' (mem_univ l) (mem_univ m) hne) hl hm

private theorem vertex_mem_open_cell (R : CellRealization K M) (i : Fin v) :
    R.vertexPoint i ∈ K.map 0 (R.vertexCell i) '' Metric.ball 0 1 := by
  rw [← R.vertexOpenCell]
  exact mem_singleton _

private theorem edge_mem_open_cell (R : CellRealization K M) (a : Fin e) {s : EdgeDomain}
    (hs : s ∈ positiveWeights) : R.edgeMap a s ∈ K.map 1 (R.edgeCell a) '' Metric.ball 0 1 := by
  rw [← R.edgeOpenCell]
  exact ⟨s, hs, rfl⟩

/-- Distinct mesh vertices give distinct points of the realized CW complex. -/
theorem vertexPoint_injective (R : CellRealization K M) : Function.Injective R.vertexPoint := by
  intro i j he
  have h := open_cell_labels_eq (l := ⟨0, R.vertexCell i⟩) (m := ⟨0, R.vertexCell j⟩)
    (vertex_mem_open_cell R i) (he.symm ▸ vertex_mem_open_cell R j)
  exact R.vertexCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)

private theorem edge_open_ne_vertex (R : CellRealization K M) (a : Fin e) {s : EdgeDomain}
    (hs : s ∈ positiveWeights) (i : Fin v) : R.edgeMap a s ≠ R.vertexPoint i := by
  intro he
  have h := open_cell_labels_eq (l := ⟨1, R.edgeCell a⟩) (m := ⟨0, R.vertexCell i⟩)
    (edge_mem_open_cell R a hs) (he.symm ▸ vertex_mem_open_cell R i)
  exact Nat.one_ne_zero (congrArg Sigma.fst h)

/-- Edge interiors identify their label and parameter. Other coincidences
come from the labelled endpoints of the edges. -/
theorem edgePoint_eq_cases (R : CellRealization K M) {a d : Fin e} {s t : EdgeDomain}
    (he : R.edgeMap a s = R.edgeMap d t) : (a = d ∧ s = t) ∨
      ∃ i j : Fin 2, s = StdSimplex.single i ∧ t = StdSimplex.single j ∧
        R.edgeCorner a i = R.edgeCorner d j := by
  rcases edge_positive_or_vertex s with hs | ⟨i, rfl⟩
  · rcases edge_positive_or_vertex t with ht | ⟨j, rfl⟩
    · have h := open_cell_labels_eq (l := ⟨1, R.edgeCell a⟩) (m := ⟨1, R.edgeCell d⟩)
        (edge_mem_open_cell R a hs) (he.symm ▸ edge_mem_open_cell R d ht)
      have had := R.edgeCell.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
      subst d
      exact Or.inl ⟨rfl, R.edgeInjOn a hs ht he⟩
    · rw [R.edgeVertex] at he
      exact (edge_open_ne_vertex R a hs (R.edgeCorner d j) he).elim
  · rw [R.edgeVertex] at he
    rcases edge_positive_or_vertex t with ht | ⟨j, rfl⟩
    · exact (edge_open_ne_vertex R d ht (R.edgeCorner a i) he.symm).elim
    · rw [R.edgeVertex] at he
      exact Or.inr ⟨i, j, rfl, rfl, vertexPoint_injective R he⟩

/-- A vertex on a closed edge is one of that edge's two labelled ends. -/
theorem edge_range_vertex_cases (R : CellRealization K M) {a : Fin e} {x y i : Fin v}
    (hend : M.ends a = s(x, y)) (hi : R.vertexPoint i ∈ range (R.edgeMap a)) : i = x ∨ i = y := by
  obtain ⟨s, hs⟩ := hi
  rcases edge_positive_or_vertex s with hp | ⟨j, rfl⟩
  · exact (edge_open_ne_vertex R a hp i hs).elim
  rw [R.edgeVertex] at hs
  have hji := vertexPoint_injective R hs
  have h := Sym2.eq_iff.mp ((R.edgeEnds a).symm.trans hend)
  rcases h with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ <;> fin_cases j
  · exact Or.inl (hji.symm.trans h₀)
  · exact Or.inr (hji.symm.trans h₁)
  · exact Or.inr (hji.symm.trans h₀)
  · exact Or.inl (hji.symm.trans h₁)

/-- Distinct realized edges meet only at mesh vertices. -/
theorem edge_range_common_vertex (R : CellRealization K M) {a d : Fin e} (hne : a ≠ d)
    {z : Y} (ha : z ∈ range (R.edgeMap a)) (hd : z ∈ range (R.edgeMap d)) :
    ∃ i : Fin v, z = R.vertexPoint i := by
  obtain ⟨s, hs⟩ := ha
  obtain ⟨t, ht⟩ := hd
  rcases edgePoint_eq_cases R (hs.trans ht.symm) with ⟨he, _⟩ | ⟨i, _, rfl, _, _⟩
  · exact (hne he).elim
  · rw [R.edgeVertex] at hs
    exact ⟨R.edgeCorner a i, hs.symm⟩

end Bolza.TorusSideHandleEdgeCells
