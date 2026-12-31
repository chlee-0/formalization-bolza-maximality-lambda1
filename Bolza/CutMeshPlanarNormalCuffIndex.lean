/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshIncidenceCounts
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Logic.Equiv.Fin.Rotate

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalCuffIndex

open Set
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshIncidenceCounts

variable {v e f b : ℕ}

/-- Traverse one step around the same labelled cuff. -/
def nextCuffIndex (M : SurfaceMesh v e f b) : Equiv.Perm (BoundaryIndex M) :=
  Equiv.sigmaCongrRight (fun i : Fin b => finRotate ((M.cycle i).length + 1))

def cuffIndexVertex (M : SurfaceMesh v e f b) (p : BoundaryIndex M) : Fin v :=
  (M.cycle p.1).vertex p.2

def cuffIndexEdge (M : SurfaceMesh v e f b) (p : BoundaryIndex M) : Fin e :=
  (M.cycle p.1).edge p.2

private theorem cuff_index_injective {α : Type*} {n : Fin b → ℕ}
    (F : ∀ i, Fin (n i) → α) (hf : ∀ i, Function.Injective (F i))
    (hd : Pairwise (fun i j => Disjoint (range (F i)) (range (F j)))) :
    Function.Injective (fun p : Σ i, Fin (n i) => F p.1 p.2) := by
  rintro ⟨i, j⟩ ⟨i', j'⟩ h
  by_cases he : i = i'
  · subst i'
    have hj := hf i h
    exact congrArg (fun k => Sigma.mk i k) hj
  · exact ((Set.disjoint_left.mp (hd he)) ⟨j, rfl⟩ ⟨j', h.symm⟩).elim

theorem cuffIndexVertex_injective (M : SurfaceMesh v e f b) : Function.Injective (cuffIndexVertex M) :=
  cuff_index_injective (fun i => (M.cycle i).vertex) (fun i => (M.cycle i).vertex_injective) M.cycleVertices

theorem cuffIndexEdge_injective (M : SurfaceMesh v e f b) : Function.Injective (cuffIndexEdge M) :=
  cuff_index_injective (fun i => (M.cycle i).edge) (fun i => (M.cycle i).edge_injective) M.cycleEdges

theorem cuffIndexEdge_mem (M : SurfaceMesh v e f b) (p : BoundaryIndex M) :
    cuffIndexEdge M p ∈ M.boundaryEdges :=
  (M.boundaryCover _).mpr ⟨p.1, p.2, rfl⟩

theorem cuffIndexVertex_mem_iff (M : SurfaceMesh v e f b) (a : Fin v) :
    a ∈ boundaryVertices M ↔ ∃ p : BoundaryIndex M, cuffIndexVertex M p = a := by
  classical
  rw [boundaryVertices, Finset.mem_image]
  simp only [Finset.mem_univ, true_and, cuffIndexVertex]

private theorem boundaryCycle_edgeEnds_rotate {ends : Fin e → Sym2 (Fin v)}
    (C : BoundaryCycle ends) (j : Fin (C.length + 1)) :
    ends (C.edge j) = s(C.vertex j, C.vertex (finRotate (C.length + 1) j)) := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [finRotate_last]
    exact C.close
  · have hk : finRotate (C.length + 1) k.castSucc = k.succ := finRotate_of_lt k.isLt
    rw [hk]
    exact C.along k

theorem cuffIndexEdge_ends (M : SurfaceMesh v e f b) (p : BoundaryIndex M) :
    M.ends (cuffIndexEdge M p) = s(cuffIndexVertex M p, cuffIndexVertex M (nextCuffIndex M p)) := by
  rcases p with ⟨i, j⟩
  exact boundaryCycle_edgeEnds_rotate (M.cycle i) j

end Bolza.CutMeshPlanarNormalCuffIndex
