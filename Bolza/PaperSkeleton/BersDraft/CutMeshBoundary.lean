/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshPrimal

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshBoundary

open CutMeshBase CutMeshPrimal

variable {v e f b : ℕ}

/-- The selected edge is the closing slot of each labelled boundary cycle. -/
def closingEdges (M : SurfaceMesh v e f b) : Finset (Fin e) :=
  Finset.univ.image (fun i => (M.cycle i).edge (Fin.last (M.cycle i).length))

theorem closingEdges_subset_boundary (M : SurfaceMesh v e f b) :
    closingEdges M ⊆ M.boundaryEdges := by
  intro a ha
  unfold closingEdges at ha
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ha
  exact (M.boundaryCover a).mpr ⟨i, Fin.last (M.cycle i).length, hi⟩

theorem card_closingEdges (M : SurfaceMesh v e f b) : (closingEdges M).card = b := by
  have hinj : Function.Injective (fun i : Fin b => (M.cycle i).edge (Fin.last (M.cycle i).length)) := by
    intro i j h
    by_contra hne
    exact Set.disjoint_left.mp (M.cycleEdges hne)
      ⟨Fin.last (M.cycle i).length, rfl⟩ ⟨Fin.last (M.cycle j).length, h.symm⟩
  simpa only [closingEdges, Finset.card_univ, Fintype.card_fin] using
    Finset.card_image_of_injective Finset.univ hinj

private theorem along_edge_retained (M : SurfaceMesh v e f b) (kept : Finset (Fin e))
    (hb : M.boundaryEdges ⊆ kept) (i : Fin b) (k : Fin (M.cycle i).length) :
    (M.cycle i).edge k.castSucc ∈ kept \ closingEdges M := by
  apply Finset.mem_sdiff.mpr
  refine ⟨hb ((M.boundaryCover _).mpr ⟨i, k.castSucc, rfl⟩), ?_⟩
  intro hm
  unfold closingEdges at hm
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hm
  by_cases hij : i = j
  · subst j
    exact Fin.castSucc_ne_last k ((M.cycle i).edge_injective hj.symm)
  · exact Set.disjoint_left.mp (M.cycleEdges hij)
      ⟨k.castSucc, rfl⟩ ⟨Fin.last (M.cycle j).length, hj⟩

private theorem path_reaches_last {ends : Fin e → Sym2 (Fin v)} (C : BoundaryCycle ends)
    (kept : Finset (Fin e)) (h : ∀ k : Fin C.length, C.edge k.castSucc ∈ kept) :
    (primal ends kept).Reachable (C.vertex 0) (C.vertex (Fin.last C.length)) := by
  have reaches (k : Fin (C.length + 1)) :
      (primal ends kept).Reachable (C.vertex 0) (C.vertex k) := by
    induction k using Fin.induction with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih => exact ih.trans (reachable_of_label (h k) (C.along k))
  exact reaches (Fin.last C.length)

theorem preconnected_after_boundary (M : SurfaceMesh v e f b)
    (kept : Finset (Fin e)) (hc : (primal M.ends kept).Preconnected)
    (hb : M.boundaryEdges ⊆ kept) :
    (primal M.ends (kept \ closingEdges M)).Preconnected := by
  apply preconnected_of_replacements hc
  intro a ha x y hxy
  by_cases hm : a ∈ closingEdges M
  · unfold closingEdges at hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    have hend := (M.cycle i).close
    rw [← hi, hend] at hxy
    exact reachable_of_unordered hxy.symm
      (path_reaches_last (M.cycle i) _ (along_edge_retained M kept hb i)).symm
  · exact reachable_of_label (Finset.mem_sdiff.mpr ⟨ha, hm⟩) hxy

end Bolza.PaperSkeleton.BersDraft.CutMeshBoundary
