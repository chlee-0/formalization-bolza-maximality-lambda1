/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshBase
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshIncidenceCounts

open CutMeshBase
open scoped BigOperators

variable {v e f b : ℕ}

/-- A point of a boundary cycle before forgetting the cycle label. -/
abbrev BoundaryIndex (M : SurfaceMesh v e f b) :=
  Σ i : Fin b, Fin ((M.cycle i).length + 1)

/-- Vertices of the disjoint labelled boundary cycles. -/
def boundaryVertices (M : SurfaceMesh v e f b) : Finset (Fin v) :=
  Finset.univ.image (fun p : BoundaryIndex M => (M.cycle p.1).vertex p.2)

private theorem injective_of_disjoint_ranges {α : Type}
    {n : Fin b → ℕ} (label : ∀ i, Fin (n i) → α)
    (hi : ∀ i, Function.Injective (label i))
    (hd : Pairwise (fun i j => Disjoint (Set.range (label i)) (Set.range (label j)))) :
    Function.Injective (fun p : Σ i, Fin (n i) => label p.1 p.2) := by
  rintro ⟨i, p⟩ ⟨j, q⟩ h
  by_cases hij : i = j
  · subst j
    have hpq : p = q := hi i h
    subst q
    rfl
  · exact (Set.disjoint_left.mp (hd hij) ⟨p, rfl⟩ ⟨q, h.symm⟩).elim

theorem card_boundaryVertices_eq_card_boundaryEdges (M : SurfaceMesh v e f b) :
    (boundaryVertices M).card = M.boundaryEdges.card := by
  let edge (p : BoundaryIndex M) := (M.cycle p.1).edge p.2
  have hboundary : M.boundaryEdges = Finset.univ.image edge := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, j, hij⟩ := (M.boundaryCover a).mp ha
      exact Finset.mem_image.mpr ⟨⟨i, j⟩, Finset.mem_univ _, hij⟩
    · intro ha
      obtain ⟨⟨i, j⟩, _, hij⟩ := Finset.mem_image.mp ha
      exact (M.boundaryCover a).mpr ⟨i, j, hij⟩
  rw [hboundary, Finset.card_image_of_injective _ (injective_of_disjoint_ranges
    (fun i => (M.cycle i).edge) (fun i => (M.cycle i).edge_injective) M.cycleEdges)]
  exact Finset.card_image_of_injective _ (injective_of_disjoint_ranges
    (fun i => (M.cycle i).vertex) (fun i => (M.cycle i).vertex_injective) M.cycleVertices)

/-- Sum a constant weight on the boundary and another weight off it. -/
theorem sum_boundary_weights {ι α : Type*} [Fintype ι] [DecidableEq ι] [AddCommMonoid α]
    (B : Finset ι) (inside onBoundary : α) :
    (∑ i, if i ∈ B then onBoundary else inside) =
      (Finset.univ \ B).card • inside + B.card • onBoundary := by
  let w (i : ι) := if i ∈ B then onBoundary else inside
  have h₁ : (∑ i ∈ Finset.univ \ B, w i) = (Finset.univ \ B).card • inside := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl (fun i hi => if_neg (Finset.mem_sdiff.mp hi).2)
  have h₂ : (∑ i ∈ B, w i) = B.card • onBoundary := by
    rw [← Finset.sum_const]
    exact Finset.sum_congr rfl (fun i hi => if_pos hi)
  change (∑ i, w i) = _
  calc
    _ = (∑ i ∈ Finset.univ \ B, w i) + ∑ i ∈ B, w i :=
      (Finset.sum_sdiff (Finset.subset_univ B)).symm
    _ = _ := by rw [h₁, h₂]

/-- Count triangle slots by edge label, with weight two on the interior
and weight one on the boundary. -/
theorem face_slot_count (M : SurfaceMesh v e f b) :
    3 * f = 2 * (Finset.univ \ M.boundaryEdges).card + M.boundaryEdges.card := by
  let label (p : Fin f × Fin 3) := M.faceEdge p.1 p.2
  have hmap : (↑(Finset.univ : Finset (Fin f × Fin 3)) : Set (Fin f × Fin 3)).MapsTo
      label (↑(Finset.univ : Finset (Fin e))) := fun p _ => Finset.mem_univ (label p)
  have hsum : (Finset.univ : Finset (Fin f × Fin 3)).card =
      ∑ a, (edgeSlots M.faceEdge a).card :=
    Finset.card_eq_sum_card_fiberwise hmap
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hsum
  rw [Nat.mul_comm 3 f, hsum]
  simp only [M.slotCount]
  rw [Nat.mul_comm 2 (Finset.univ \ M.boundaryEdges).card]
  simpa only [Nat.nsmul_eq_mul, Nat.mul_one] using
    sum_boundary_weights M.boundaryEdges (2 : ℕ) 1

end Bolza.PaperSkeleton.BersDraft.CutMeshIncidenceCounts
