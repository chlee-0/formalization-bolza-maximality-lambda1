/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandleMeshWalk
import Bolza.PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryEmbedded

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleMeshCycle

open Set Topology
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.HyperellipticQuotientSurgeryEmbedded (trans_injOn_of_opposite_ends)
open TorusSideHandleMeshWalk TorusSideHandleEdgeCells TorusSideHandleEdgePaths

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private theorem edge_meets_allowed_at_ends (R : CellRealization K M) (allowed : Finset (Fin e))
    {a : Fin e} (ha : a ∉ allowed) {x y : Fin v} (hend : M.ends a = s(x, y)) {z : Y}
    (hz : z ∈ range (R.edgeMap a)) (ht : z ∈ supportedPoints R allowed univ) :
    z = R.vertexPoint x ∨ z = R.vertexPoint y := by
  have at_end {i : Fin v} (eq : z = R.vertexPoint i) :
      z = R.vertexPoint x ∨ z = R.vertexPoint y := by
    rcases edge_range_vertex_cases R hend (eq ▸ hz) with h | h
    · exact Or.inl (eq.trans (congrArg R.vertexPoint h))
    · exact Or.inr (eq.trans (congrArg R.vertexPoint h))
  rcases ht with ⟨i, _, hi⟩ | ⟨d, hd, i, _, j, _, _, he⟩
  · exact at_end hi
  · have hne : a ≠ d := fun h => ha (h.symm ▸ hd)
    obtain ⟨k, hk⟩ := edge_range_common_vertex R hne hz he
    exact at_end hk

/-- If the chosen label itself closes, one traversal is an embedded loop. -/
theorem exists_embedded_closed_edge (R : CellRealization K M) (a : Fin e) {x : Fin v}
    (hend : M.ends a = s(x, x)) :
    ∃ P : Path (R.vertexPoint x) (R.vertexPoint x), range P = range (R.edgeMap a) ∧
      InjOn P {t : unitInterval | (t : ℝ) < 1} := by
  obtain ⟨P, hP, hcollision⟩ := exists_oriented_edge_path R a hend
  refine ⟨P, hP, ?_⟩
  intro s hs t ht he
  rcases hcollision s t he with h | ⟨_, hst | hst⟩
  · exact h
  · have ht' : (t : ℝ) < 1 := ht
    rw [hst.2] at ht'
    exact (lt_irrefl (1 : ℝ) ht').elim
  · have hs' : (s : ℝ) < 1 := hs
    rw [hst.1] at hs'
    exact (lt_irrefl (1 : ℝ) hs').elim

/-- Close a fixed traversal of an edge by an embedded return arc on the
allowed labels. The two arcs meet exactly at their shared endpoints. -/
theorem exists_embedded_return_of_edge_path (R : CellRealization K M) (allowed : Finset (Fin e))
    {a : Fin e} (ha : a ∉ allowed) {x y : Fin v} (hend : M.ends a = s(x, y)) (hxy : x ≠ y)
    (A : Path (R.vertexPoint x) (R.vertexPoint y)) (hA : range A = range (R.edgeMap a))
    (hAi : Function.Injective A) (hreach : (primal M.ends allowed).Reachable y x) :
    ∃ B : Path (R.vertexPoint y) (R.vertexPoint x), range B ⊆ supportedPoints R allowed univ ∧
      InjOn (A.trans B) {t : unitInterval | (t : ℝ) < 1} := by
  obtain ⟨w⟩ := hreach
  let p := w.toPath
  obtain ⟨B, hB, hBin⟩ := exists_path_of_simple_walk R allowed p.val p.property
  have hBi := hB hxy.symm
  have hBsup : range B ⊆ supportedPoints R allowed univ :=
    hBin.trans (supportedPoints_mono R allowed (subset_univ _))
  refine ⟨B, hBsup, trans_injOn_of_opposite_ends A B hAi hBi ?_⟩
  intro s t he
  have hAz : A s ∈ range (R.edgeMap a) := hA ▸ mem_range_self s
  have hBz : A s ∈ supportedPoints R allowed univ := hBsup ⟨t, he.symm⟩
  rcases edge_meets_allowed_at_ends R allowed ha hend hAz hBz with h | h
  · exact Or.inl ⟨hAi (h.trans A.source.symm), hBi (he.symm.trans (h.trans B.target.symm))⟩
  · exact Or.inr ⟨hAi (h.trans A.target.symm), hBi (he.symm.trans (h.trans B.source.symm))⟩

/-- A chosen edge with distinct endpoints closes along a simple return
arc on allowed labels. -/
theorem exists_embedded_edge_return (R : CellRealization K M) (allowed : Finset (Fin e))
    {a : Fin e} (ha : a ∉ allowed) {x y : Fin v} (hend : M.ends a = s(x, y)) (hxy : x ≠ y)
    (hreach : (primal M.ends allowed).Reachable y x) :
    ∃ (A : Path (R.vertexPoint x) (R.vertexPoint y)) (B : Path (R.vertexPoint y) (R.vertexPoint x)),
      range A = range (R.edgeMap a) ∧ range B ⊆ supportedPoints R allowed univ ∧
      InjOn (A.trans B) {t : unitInterval | (t : ℝ) < 1} := by
  obtain ⟨A, hA, hAc⟩ := exists_oriented_edge_path R a hend
  have hAi : Function.Injective A := by
    intro s t h
    exact (hAc s t h).elim id fun he => (hxy he.1).elim
  obtain ⟨B, hB, hi⟩ := exists_embedded_return_of_edge_path R allowed ha hend hxy A hA hAi hreach
  exact ⟨A, B, hA, hB, hi⟩

end Bolza.TorusSideHandleMeshCycle
