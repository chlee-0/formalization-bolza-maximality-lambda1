/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleEdgePaths
public import Bolza.PaperSkeleton.BersDraft.CutMeshPrimal
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Bolza.PaperSkeleton.MetricPants.ReferencePathJoin

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleMeshWalk

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshPrimal
open PaperSkeleton.MetricPants.ReferencePathJoin (trans_injective)
open TorusSideHandleEdgeCells TorusSideHandleEdgePaths

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

/-- The vertices in a walk's support and the allowed closed edges with
both ends in that support. -/
def supportedPoints (R : CellRealization K M) (allowed : Finset (Fin e)) (V : Set (Fin v)) : Set Y :=
  {z | (∃ i ∈ V, z = R.vertexPoint i) ∨
    ∃ a ∈ allowed, ∃ i ∈ V, ∃ j ∈ V, M.ends a = s(i, j) ∧ z ∈ range (R.edgeMap a)}

theorem supportedPoints_mono (R : CellRealization K M) (allowed : Finset (Fin e))
    {V W : Set (Fin v)} (h : V ⊆ W) : supportedPoints R allowed V ⊆ supportedPoints R allowed W := by
  rintro z (⟨i, hi, hz⟩ | ⟨a, ha, i, hi, j, hj, he, hz⟩)
  · exact Or.inl ⟨i, h hi, hz⟩
  · exact Or.inr ⟨a, ha, i, h hi, j, h hj, he, hz⟩

private theorem vertex_of_edge_in_support (R : CellRealization K M) {a : Fin e}
    {i j k : Fin v} {V : Set (Fin v)} (hi : i ∈ V) (hj : j ∈ V)
    (hend : M.ends a = s(i, j)) (hk : R.vertexPoint k ∈ range (R.edgeMap a)) : k ∈ V := by
  rcases edge_range_vertex_cases R hend hk with rfl | rfl
  · exact hi
  · exact hj

private theorem edge_meets_support_at_target (R : CellRealization K M) (allowed : Finset (Fin e))
    {a : Fin e} {x u : Fin v} {V : Set (Fin v)} (hx : x ∉ V) (he : M.ends a = s(x, u))
    {z : Y} (hz : z ∈ range (R.edgeMap a)) (hV : z ∈ supportedPoints R allowed V) :
    z = R.vertexPoint u := by
  have at_target {i : Fin v} (hi : i ∈ V) (eq : z = R.vertexPoint i) :
      z = R.vertexPoint u := by
    rcases edge_range_vertex_cases R he (eq ▸ hz) with h | h
    · exact (hx (h ▸ hi)).elim
    · exact eq.trans (congrArg R.vertexPoint h)
  rcases hV with ⟨i, hi, eq⟩ | ⟨d, _, i, hi, j, hj, hend, hd⟩
  · exact at_target hi eq
  · have hne : a ≠ d := by
      intro had
      have hends : s(x, u) = s(i, j) := he.symm.trans ((congrArg M.ends had).trans hend)
      rcases Sym2.eq_iff.mp hends with ⟨h, _⟩ | ⟨h, _⟩
      · exact hx (h.symm ▸ hi)
      · exact hx (h.symm ▸ hj)
    obtain ⟨k, eq⟩ := edge_range_common_vertex R hne hz hd
    exact at_target (vertex_of_edge_in_support R hi hj hend (eq ▸ hd)) eq

/-- A simple walk in the allowed labelled graph gives an embedded arc
on the closed mesh edges when its endpoints differ. -/
theorem exists_path_of_simple_walk (R : CellRealization K M) (allowed : Finset (Fin e))
    {x y : Fin v} (w : (primal M.ends allowed).Walk x y) (hw : w.IsPath) :
    ∃ P : Path (R.vertexPoint x) (R.vertexPoint y),
      (x ≠ y → Function.Injective P) ∧
      range P ⊆ supportedPoints R allowed {i | i ∈ w.support} := by
  induction w with
  | @nil x =>
    refine ⟨Path.refl (R.vertexPoint x), fun hn => (hn rfl).elim, ?_⟩
    rintro z ⟨t, ht⟩
    exact Or.inl ⟨x, by simp, ht.symm⟩
  | @cons x u y adj tail ih =>
    obtain ⟨htail, hx⟩ := (SimpleGraph.Walk.cons_isPath_iff adj tail).mp hw
    obtain ⟨⟨a, ha, hend⟩, hxu⟩ := primal_adj.mp adj
    obtain ⟨A, hA, hAc⟩ := exists_oriented_edge_path R a hend
    have hAi : Function.Injective A := by
      intro s t he
      exact (hAc s t he).elim id fun h => (hxu h.1).elim
    have hAin : range A ⊆ supportedPoints R allowed {i | i ∈ (SimpleGraph.Walk.cons adj tail).support} := by
      intro z hz
      exact Or.inr ⟨a, ha, x, (SimpleGraph.Walk.cons adj tail).start_mem_support,
        u, by simp only [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ tail.start_mem_support,
        hend, hA ▸ hz⟩
    by_cases huy : u = y
    · subst y
      exact ⟨A, fun _ => hAi, hAin⟩
    obtain ⟨B, hBi, hBin⟩ := ih htail
    refine ⟨A.trans B, fun _ => trans_injective A B hAi (hBi huy) ?_, ?_⟩
    · intro z hAz hBz
      exact edge_meets_support_at_target R allowed hx hend (hA ▸ hAz) (hBin hBz)
    · rw [Path.trans_range]
      apply union_subset hAin
      apply hBin.trans
      apply supportedPoints_mono R allowed
      intro i hi
      exact List.mem_cons_of_mem _ hi

end Bolza.TorusSideHandleMeshWalk
