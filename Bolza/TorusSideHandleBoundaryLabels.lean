/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusSideHandlePrimalLabels
public import Bolza.TorusSideHandleMeshCounts

@[expose] public section
set_option autoImplicit false

namespace Bolza.TorusSideHandleBoundaryLabels

open PaperSkeleton.BersDraft.CutMeshBase PaperSkeleton.BersDraft.CutMeshPrimal
open PaperSkeleton.BersDraft.CutMeshBoundary PaperSkeleton.BersDraft.CutMeshDualTree
open TorusSideHandlePrimalLabels TorusSideHandleMeshCounts

variable {v e f : ℕ} {ends : Fin e → Sym2 (Fin v)}

private def pathVertices (C : BoundaryCycle ends) : Finset (Fin v) :=
  Finset.univ.image C.vertex

private def pathEdges (C : BoundaryCycle ends) : Finset (Fin e) :=
  Finset.univ.image (fun i : Fin C.length => C.edge i.castSucc)

private theorem rooted_boundary_path (C : BoundaryCycle ends) :
    RootedLabels ends (C.vertex 0) (pathVertices C) (pathEdges C) := by
  have hv (i : Fin (C.length + 1)) : C.vertex i ∈ pathVertices C :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  have he (i : Fin C.length) : C.edge i.castSucc ∈ pathEdges C :=
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
  refine ⟨hv 0, ?_, ?_, ?_⟩
  · intro a ha
    unfold pathEdges at ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
    exact ⟨C.vertex i.castSucc, hv i.castSucc, C.vertex i.succ, hv i.succ, C.along i⟩
  · have reach (i : Fin (C.length + 1)) :
        (primal ends (pathEdges C)).Reachable (C.vertex 0) (C.vertex i) := by
      induction i using Fin.induction with
      | zero => exact SimpleGraph.Reachable.refl _
      | succ i ih => exact ih.trans (reachable_of_label (he i) (C.along i))
    intro x hx
    unfold pathVertices at hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact reach i
  · have hinj : Function.Injective (fun i : Fin C.length => C.edge i.castSucc) :=
      C.edge_injective.comp (Fin.castSucc_injective _)
    rw [pathEdges, pathVertices, Finset.card_image_of_injective _ hinj,
      Finset.card_image_of_injective _ C.vertex_injective]
    simp

private theorem pathEdges_eq_boundary_sdiff (M : SurfaceMesh v e f 1) :
    pathEdges (M.cycle 0) = M.boundaryEdges \ closingEdges M := by
  ext a
  constructor
  · intro ha
    unfold pathEdges at ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    apply Finset.mem_sdiff.mpr
    refine ⟨(M.boundaryCover _).mpr ⟨0, j.castSucc, rfl⟩, ?_⟩
    intro hclose
    unfold closingEdges at hclose
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hclose
    have hzero : i = 0 := Subsingleton.elim _ _
    subst i
    exact Fin.castSucc_ne_last j ((M.cycle 0).edge_injective hi.symm)
  · intro ha
    obtain ⟨hb, hn⟩ := Finset.mem_sdiff.mp ha
    obtain ⟨i, j, hj⟩ := (M.boundaryCover a).mp hb
    have hzero : i = 0 := Subsingleton.elim _ _
    subst i
    have hlast : j ≠ Fin.last (M.cycle 0).length := by
      rintro rfl
      unfold closingEdges at hn
      exact hn (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, hj⟩)
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hlast
    unfold pathEdges
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hj⟩

/-- On a one-boundary mesh of Euler characteristic minus one, choose a
primal spanning set that contains the opened boundary path. The two labels
outside both trees and the boundary closing edge are interior labels. -/
theorem exists_primal_dual_labels (M : SurfaceMesh v e f 1) (hχ : (v : ℤ) - e + f = -1) :
    ∃ (dualEdges treeEdges : Finset (Fin e)),
      DualTree M Finset.univ dualEdges ∧ treeEdges ⊆ retained M dualEdges ∧
      M.boundaryEdges \ closingEdges M ⊆ treeEdges ∧
      RootedLabels M.ends ((M.cycle 0).vertex 0) Finset.univ treeEdges ∧
      (retained M dualEdges \ treeEdges).card = 2 ∧
      Disjoint (retained M dualEdges \ treeEdges) M.boundaryEdges := by
  obtain ⟨dualEdges, hd⟩ := exists_dualTree M
  obtain ⟨hc, hb, _⟩ := retained_facts M hd hχ
  have hb' : pathEdges (M.cycle 0) ⊆ retained M dualEdges := (pathEdges_eq_boundary_sdiff M).symm ▸ hb
  obtain ⟨treeEdges, hsub, hcontains, htree⟩ :=
    exists_spanning_labels (retained M dualEdges) hc (rooted_boundary_path (M.cycle 0)) hb'
  have hboundary : M.boundaryEdges \ closingEdges M ⊆ treeEdges :=
    pathEdges_eq_boundary_sdiff M ▸ hcontains
  have hcard : treeEdges.card + 1 = v := by
    simpa only [Finset.card_univ, Fintype.card_fin] using htree.card_eq
  obtain ⟨hleft, hinterior⟩ := leftover_labels M hd hχ hsub hcard hboundary
  exact ⟨dualEdges, treeEdges, hd, hsub, hboundary, htree, hleft, hinterior⟩

end Bolza.TorusSideHandleBoundaryLabels
