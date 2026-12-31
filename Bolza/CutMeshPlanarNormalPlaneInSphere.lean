/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.ThinPartFermi
public import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.CutMeshPlanarNormalPlaneInSphere

open Set Metric Topology
open ThinPartFermi (Plane)

/-- The finite chart of the compactified plane. -/
abbrev includePlane : Plane → OnePoint Plane := (↑)

theorem includePlane_embedding : IsOpenEmbedding includePlane :=
  OnePoint.isOpenEmbedding_coe

theorem includePlane_mem_image_iff {A : Set Plane} {x : Plane} :
    includePlane x ∈ includePlane '' A ↔ x ∈ A := by
  constructor
  · rintro ⟨y, hy, h⟩
    exact includePlane_embedding.injective h ▸ hy
  · exact mem_image_of_mem includePlane

theorem interior_includePlane_image (A : Set Plane) :
    interior (includePlane '' A) = includePlane '' interior A := by
  have hsub : interior (includePlane '' A) ⊆ range includePlane :=
    interior_subset.trans (image_subset_range _ _)
  rw [← image_preimage_eq_of_subset hsub,
    includePlane_embedding.isOpenMap.preimage_interior_eq_interior_preimage includePlane_embedding.continuous,
    preimage_image_eq _ includePlane_embedding.injective]

theorem closure_includePlane_ball (x : Plane) {r : ℝ} (hr : r ≠ 0) :
    closure (includePlane '' ball x r) = includePlane '' closedBall x r := by
  refine Subset.antisymm
    (closure_minimal (image_mono ball_subset_closedBall)
      ((isCompact_closedBall x r).image includePlane_embedding.continuous).isClosed) ?_
  rw [← closure_ball x hr]
  exact image_closure_subset_closure_image includePlane_embedding.continuous

theorem frontier_includePlane_ball (x : Plane) {r : ℝ} (hr : r ≠ 0) :
    frontier (includePlane '' ball x r) = includePlane '' sphere x r := by
  rw [frontier, closure_includePlane_ball x hr, interior_includePlane_image, isOpen_ball.interior_eq,
    ← image_sdiff includePlane_embedding.injective, closedBall_sdiff_ball]

theorem frontier_includePlane_closedBall (x : Plane) {r : ℝ} (hr : r ≠ 0) :
    frontier (includePlane '' closedBall x r) = includePlane '' sphere x r := by
  have hc : IsClosed (includePlane '' closedBall x r) :=
    ((isCompact_closedBall x r).image includePlane_embedding.continuous).isClosed
  rw [frontier, hc.closure_eq, interior_includePlane_image, interior_closedBall x hr,
    ← image_sdiff includePlane_embedding.injective, closedBall_sdiff_ball]

end Bolza.CutMeshPlanarNormalPlaneInSphere
