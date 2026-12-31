/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFanCoverage

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutMarkedClipping

open Set Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutTopologyCuffAxes CutTopologyCellRegions CutTopologyPolygonBoundary
open CutTopologySideEndpointMarks CutTopologyMarkedCellRefinement
open ThinPartNativeDirichlet ThinPartBisectorMeasure
open ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X}

/-- Repeat cuff labels to apply the finite marked-cell construction. The
surjection preserves the trace set used to clip the Dirichlet cell. -/
theorem exists_cuff_index [NeZero n] (hn : n ≤ 3) :
    ∃ p : Fin 3 → Fin n, Function.Surjective p := by
  let p (i : Fin 3) : Fin n :=
    if h : i.val < n then ⟨i.val, h⟩ else ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
  refine ⟨p, fun i => ⟨⟨i.val, i.isLt.trans_le hn⟩, ?_⟩⟩
  simp only [p, dif_pos i.isLt] <;> rfl

/-- The finite marked regions upstairs. Repeated labels are used only
for the cut of the Dirichlet cell, before assigning physical banks. -/
structure MarkedClipping (c : Fin n → SimpleGeodesic X) (o : ℍ) where
  index : Fin 3 → Fin n
  index_surjective : Function.Surjective index
  axes : CuffAxes (c ∘ index)
  center : regions axes o → centers axes o
  region_eq : ∀ R, weakRegion axes o (center R).val = R.val
  marks : Set ℍ
  marksFinite : marks.Finite
  marksInCell : marks ⊆ cell X.group o
  pairedMarks : ∀ g : X.group, (g : ℍ ≃ᵢ ℍ).symm '' (marks ∩ cellOverlap X.group o g) =
    marks ∩ cellOverlap X.group o g⁻¹
  frontier_eq : ∀ R : regions axes o,
    frontier R.val = ⋃ e : markedSegments (coordinates '' marks) R.val, segment ℝ e.val.1 e.val.2

theorem exists_marked_clipping [NeZero n] (hn : n ≤ 3)
    (c : Fin n → SimpleGeodesic X) (o : ℍ) : Nonempty (MarkedClipping c o) := by
  classical
  obtain ⟨p, hp⟩ := exists_cuff_index hn
  obtain ⟨A⟩ := exists_cuffAxes (c ∘ p)
  obtain ⟨M⟩ := exists_sideEndpointMarks A o
  obtain ⟨W, hW, hcell, hpair, hfrontier⟩ := exists_common_marked_refinement M
  exact ⟨⟨p, hp, A, fun R => R.property.choose, fun R => R.property.choose_spec,
    W, hW, hcell, hpair, hfrontier⟩⟩

theorem cuff_trace_eq {o : ℍ} (P : MarkedClipping c o) :
    (⋃ i, range ((c ∘ P.index) i).path) = ⋃ i, range (c i).path :=
  P.index_surjective.iUnion_comp (fun i => range (c i).path)

end Bolza.TorusTwoHoledCutMarkedClipping
