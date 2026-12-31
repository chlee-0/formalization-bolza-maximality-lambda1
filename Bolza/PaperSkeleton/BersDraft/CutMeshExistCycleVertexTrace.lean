/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshCellRealization
public import Bolza.PaperSkeleton.BersDraft.CutMeshIncidenceCounts
import Bolza.TorusSideHandleEdgeCells

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCycleVertexTrace

open Set Topology Convexity
open CutMeshBase CutMeshCellRealization CutMeshIncidenceCounts
open TorusSideHandleEdgeCells

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private theorem first_end_mem_edge (R : CellRealization K M) {a : Fin e} {x y : Fin v}
    (h : M.ends a = s(x, y)) : R.vertexPoint x ∈ range (R.edgeMap a) := by
  rcases Sym2.eq_iff.mp ((R.edgeEnds a).symm.trans h) with ⟨h₀, _⟩ | ⟨_, h₁⟩
  · exact ⟨StdSimplex.single 0, (R.edgeVertex a 0).trans (congrArg R.vertexPoint h₀)⟩
  · exact ⟨StdSimplex.single 1, (R.edgeVertex a 1).trans (congrArg R.vertexPoint h₁)⟩

/-- The actual closed cycle traces detect exactly the numbered boundary
vertices of any realized mesh. -/
theorem boundaryVertices_iff_cycle_trace (R : CellRealization K M) (a : Fin v) :
    a ∈ boundaryVertices M ↔
      ∃ i : Fin b, R.vertexPoint a ∈ ⋃ j, range (R.edgeMap ((M.cycle i).edge j)) := by
  constructor
  · intro ha
    obtain ⟨⟨i, j⟩, _, he⟩ := Finset.mem_image.mp ha
    change (M.cycle i).vertex j = a at he
    refine ⟨i, mem_iUnion.mpr ⟨j, ?_⟩⟩
    rw [← he]
    refine Fin.lastCases ?_ (fun l => ?_) j
    · exact first_end_mem_edge R (M.cycle i).close
    · exact first_end_mem_edge R ((M.cycle i).along l)
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hi
    have hv (l : Fin ((M.cycle i).length + 1)) (h : a = (M.cycle i).vertex l) :
        a ∈ boundaryVertices M :=
      Finset.mem_image.mpr ⟨⟨i, l⟩, Finset.mem_univ _, h.symm⟩
    revert hj
    refine Fin.lastCases ?_ (fun l => ?_) j
    · intro h
      rcases edge_range_vertex_cases R (M.cycle i).close h with h | h
      · exact hv _ h
      · exact hv _ h
    · intro h
      rcases edge_range_vertex_cases R ((M.cycle i).along l) h with h | h
      · exact hv _ h
      · exact hv _ h

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCycleVertexTrace
