/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
public import Bolza.PaperSkeleton.BersDraft.CutMeshSideData
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoverage

open Set Topology Convexity Model Geodesics
open CutMeshBase CutMeshCellRealization CutMeshSideData CutMeshEqualityPantsDisk
open CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCWInputs

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffCollars c}
variable {C : CutCore A} {k : Fin C.count} {K : PieceCW C k}

private theorem edge_occurs (T : SideMeshData C k K) (a : Fin T.e) :
    ∃ p : Fin T.f × Fin 3, T.mesh.faceEdge p.1 p.2 = a := by
  have hp : 0 < (edgeSlots T.mesh.faceEdge a).card := by
    rw [T.mesh.slotCount]
    split <;> omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hp
  exact ⟨p, (mem_edgeSlots _ _ _).mp hp⟩

private theorem corner_occurs (T : SideMeshData C k K) (a : Fin T.v) :
    ∃ p : Fin T.f × Fin 3, T.mesh.corner p.1 p.2 = a := by
  by_contra h
  have hempty : (Finset.univ : Finset (Fin T.f × Fin 3)).filter
      (fun p => T.mesh.corner p.1 p.2 = a) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact h ⟨p, (Finset.mem_filter.mp hp).2⟩
  have ha := T.vertexAngle a
  rw [hempty, Finset.sum_empty] at ha
  have hpi := Real.pi_pos
  split at ha <;> linarith

private theorem cell_dim_cases {n : ℕ} (i : K.complex.cell n) :
    n = 0 ∨ n = 1 ∨ n = 2 := by
  by_contra hn
  have he : n = (n - 3) + 3 := by omega
  exact (K.dim (n - 3)).false (cast (congrArg K.complex.cell he) i)

/-- Every point is hit by a closed triangle. For points on a lower
dimensional cell, use the actual side or corner of an incident triangle. -/
theorem facePoint_surjective (T : SideMeshData C k K) :
    Function.Surjective (facePoint T.cells) := by
  letI pieceComplex : CWComplex (univ : Set (C.piece k)) := K.complex
  intro y
  have hy : y ∈ ⋃ n : ℕ, ⋃ i : K.complex.cell n, K.complex.map n i '' Metric.ball 0 1 := by
    rw [show (⋃ n : ℕ, ⋃ i : K.complex.cell n, K.complex.map n i '' Metric.ball 0 1) =
      (univ : Set (C.piece k)) from CWComplex.iUnion_openCell_eq_complex]
    exact mem_univ _
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hn
  rcases cell_dim_cases i with rfl | rfl | rfl
  · obtain ⟨a, rfl⟩ := T.cells.vertexCell.surjective i
    rw [← T.cells.vertexOpenCell] at hi
    obtain ⟨p, hp⟩ := corner_occurs T a
    refine ⟨⟨p.1, StdSimplex.single p.2⟩, ?_⟩
    change T.cells.faceMap p.1 (StdSimplex.single p.2) = y
    rw [T.cells.faceVertex, hp]
    exact (Set.mem_singleton_iff.mp hi).symm
  · obtain ⟨a, rfl⟩ := T.cells.edgeCell.surjective i
    rw [← T.cells.edgeOpenCell] at hi
    obtain ⟨t, _, ht⟩ := hi
    obtain ⟨p, hp⟩ := edge_occurs T a
    refine ⟨slotPoint T.cells p t, ?_⟩
    rw [facePoint_slotPoint, hp]
    exact ht
  · obtain ⟨q, rfl⟩ := T.cells.faceCell.surjective i
    rw [← T.cells.faceOpenCell] at hi
    obtain ⟨t, _, ht⟩ := hi
    exact ⟨⟨q, t⟩, ht⟩

theorem cutPoint_quotient (T : SideMeshData C k K) (removed : Finset (Fin T.e)) :
    IsQuotientMap (cutPoint T.cells removed) := by
  have h : Continuous (cutPoint T.cells removed) := (cutPoint T.cells removed).continuous
  apply h.isClosedMap.isQuotientMap h
  intro y
  obtain ⟨p, hp⟩ := facePoint_surjective T y
  exact ⟨Quot.mk _ p, (cutPoint_mk T.cells removed p).trans hp⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCoverage
