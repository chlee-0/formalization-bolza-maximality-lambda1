/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
public import Bolza.PaperSkeleton.BersDraft.CutMeshIncidenceCounts
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Lean.Elab.Tactic.Omega

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleFaceCover

open Set Topology Convexity
open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshCellRealization
open PaperSkeleton.BersDraft.CutMeshEqualityPantsDisk
open PaperSkeleton.BersDraft.CutMeshIncidenceCounts (boundaryVertices)
open scoped BigOperators

variable {Y : Type} [TopologicalSpace Y] {v e f b : ℕ}
variable {K : CWComplex (univ : Set Y)} {M : SurfaceMesh v e f b}

private theorem edge_occurs (M : SurfaceMesh v e f b) (a : Fin e) :
    ∃ p : Fin f × Fin 3, M.faceEdge p.1 p.2 = a := by
  have hp : 0 < (edgeSlots M.faceEdge a).card := by
    rw [M.slotCount]
    split <;> omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hp
  exact ⟨p, (mem_edgeSlots _ _ _).mp hp⟩

private theorem cell_dim_cases (hdim : ∀ d, IsEmpty (K.cell (d + 3))) {n : ℕ} (i : K.cell n) :
    n = 0 ∨ n = 1 ∨ n = 2 := by
  by_contra hn
  have he : n = (n - 3) + 3 := by omega
  exact (hdim (n - 3)).false (cast (congrArg K.cell he) i)

/-- Every vertex occurs in a triangle when its angle sum is positive. This
is the corner-incidence argument for any number of boundary circles. -/
theorem corners_of_angle_sums (M : SurfaceMesh v e f b) (angle : Fin f → Fin 3 → ℝ)
    (hangle : ∀ a : Fin v,
      (∑ p ∈ (Finset.univ : Finset (Fin f × Fin 3)).filter (fun p => M.corner p.1 p.2 = a),
        angle p.1 p.2) = if a ∈ boundaryVertices M then Real.pi else 2 * Real.pi) :
    ∀ a : Fin v, ∃ p : Fin f × Fin 3, M.corner p.1 p.2 = a := by
  intro a
  by_contra h
  have hempty : (Finset.univ : Finset (Fin f × Fin 3)).filter
      (fun p => M.corner p.1 p.2 = a) = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    exact h ⟨p, (Finset.mem_filter.mp hp).2⟩
  have ha := hangle a
  rw [hempty, Finset.sum_empty] at ha
  have hpi := Real.pi_pos
  split at ha <;> linarith

/-- The realized closed triangles cover a two-dimensional mesh whose
vertices all occur in faces. The proof uses the incidence labels and the
open-cell cover, and applies to a single-cuff core. -/
theorem face_cover_of_dimension_and_corners (R : CellRealization K M)
    (hdim : ∀ d, IsEmpty (K.cell (d + 3)))
    (hcorner : ∀ a : Fin v, ∃ p : Fin f × Fin 3, M.corner p.1 p.2 = a) :
    ∀ y : Y, ∃ q t, R.faceMap q t = y := by
  letI cellComplex : CWComplex (univ : Set Y) := K
  intro y
  have hy : y ∈ ⋃ n : ℕ, ⋃ i : K.cell n, K.map n i '' Metric.ball 0 1 := by
    rw [show (⋃ n : ℕ, ⋃ i : K.cell n, K.map n i '' Metric.ball 0 1) =
      (univ : Set Y) from CWComplex.iUnion_openCell_eq_complex]
    exact mem_univ _
  obtain ⟨n, hn⟩ := mem_iUnion.mp hy
  obtain ⟨i, hi⟩ := mem_iUnion.mp hn
  rcases cell_dim_cases hdim i with rfl | rfl | rfl
  · obtain ⟨a, rfl⟩ := R.vertexCell.surjective i
    rw [← R.vertexOpenCell] at hi
    obtain ⟨p, hp⟩ := hcorner a
    refine ⟨p.1, StdSimplex.single p.2, ?_⟩
    rw [R.faceVertex, hp]
    exact (Set.mem_singleton_iff.mp hi).symm
  · obtain ⟨a, rfl⟩ := R.edgeCell.surjective i
    rw [← R.edgeOpenCell] at hi
    obtain ⟨t, _, ht⟩ := hi
    obtain ⟨p, hp⟩ := edge_occurs M a
    refine ⟨p.1, (slotPoint R p t).2, ?_⟩
    change facePoint R (slotPoint R p t) = y
    rw [facePoint_slotPoint, hp]
    exact ht
  · obtain ⟨q, rfl⟩ := R.faceCell.surjective i
    rw [← R.faceOpenCell] at hi
    obtain ⟨t, _, ht⟩ := hi
    exact ⟨q, t, ht⟩

/-- The labels of the realized boundary cycles cover the compact core's
frontier when their traces are the indexed banks. -/
theorem frontier_cover_of_labelled_banks {X : Type} {ι : Type*} [TopologicalSpace X] {C : Set X}
    {K' : CWComplex (univ : Set ↥C)} (R : CellRealization K' M)
    (bank : ι → Set X) (label : Fin b ≃ ι)
    (hfront : frontier C = ⋃ i, bank i)
    (htrace : ∀ i, (⋃ j : Fin ((M.cycle i).length + 1),
      range (fun t : EdgeDomain => Subtype.val (R.edgeMap ((M.cycle i).edge j) t))) = bank (label i)) :
    ∀ z ∈ frontier C, ∃ a ∈ M.boundaryEdges, ∃ t : EdgeDomain, Subtype.val (R.edgeMap a t) = z := by
  intro z hz
  rw [hfront] at hz
  obtain ⟨k, hk⟩ := mem_iUnion.mp hz
  let i := label.symm k
  have hi : z ∈ bank (label i) := by simpa only [i, label.apply_symm_apply] using hk
  rw [← htrace i] at hi
  obtain ⟨j, hj⟩ := mem_iUnion.mp hi
  obtain ⟨t, ht⟩ := hj
  exact ⟨(M.cycle i).edge j, (M.boundaryCover _).mpr ⟨i, j, rfl⟩, t, ht⟩

end Bolza.TorusSideHandleFaceCover
