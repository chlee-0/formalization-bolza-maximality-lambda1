/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutIndexedMesh
import Bolza.TorusSideHandleEdgeCells
import Bolza.TorusSideHandleFaceCover
import all Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusSideHandleInteriorEdges

open Set Topology Convexity PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsEdgeInterval
open PaperSkeleton.BersDraft.CutMeshExistSlotReparametrization
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutIndexedMesh
open TorusSideHandleEdgeCells TorusSideHandleFaceCover

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {A : Collars c}
variable {D : Core A} {k : Fin D.count}

private theorem single_not_positive (i : Fin 2) : (StdSimplex.single i : EdgeDomain) ∉ positiveWeights := by
  intro h
  have ht := (edgeInterval_positive (StdSimplex.single i)).mp h
  fin_cases i
  · change (edgeInterval (StdSimplex.single 0)).val ∈ Ioo (0 : ℝ) 1 at ht
    rw [edgeInterval_single_zero] at ht
    exact (lt_irrefl (0 : ℝ)) ht.1
  · change (edgeInterval (StdSimplex.single 1)).val ∈ Ioo (0 : ℝ) 1 at ht
    rw [edgeInterval_single_one] at ht
    exact (lt_irrefl (1 : ℝ)) ht.2

/-- The open part of an interior label avoids the bank frontier of the
compact core. Thus the recorded compression has an inverse at that point. -/
theorem open_edge_mem_interior (T : RealizedPiece D k) {a : Fin T.e} (ha : a ∉ T.mesh.boundaryEdges)
    {s : EdgeDomain} (hs : s ∈ positiveWeights) : (T.cells.edgeMap a s).val ∈ interior (D.piece k) := by
  by_contra hz
  have hfront : frontier (D.piece k) = ⋃ q : {q : Fin n × Bool // D.incident q = k}, bank A q.val := by
    rw [frontier, (D.pieceCompact k).isClosed.closure_eq, D.pieceBoundary]
  have hb := frontier_cover_of_labelled_banks T.cells
    (fun q : {q : Fin n × Bool // D.incident q = k} => bank A q.val) T.cuffLabel hfront T.cuffTrace
  have hf : (T.cells.edgeMap a s).val ∈ frontier (D.piece k) :=
    ⟨subset_closure (T.cells.edgeMap a s).property, hz⟩
  obtain ⟨b, hbdy, t, he⟩ := hb _ hf
  have he' : T.cells.edgeMap a s = T.cells.edgeMap b t := Subtype.ext he.symm
  rcases edgePoint_eq_cases T.cells he' with ⟨hab, _⟩ | ⟨i, _, hsi, _, _⟩
  · exact ha (hab.symm ▸ hbdy)
  · exact single_not_positive i (hsi ▸ hs)

end Bolza.TorusSideHandleInteriorEdges
