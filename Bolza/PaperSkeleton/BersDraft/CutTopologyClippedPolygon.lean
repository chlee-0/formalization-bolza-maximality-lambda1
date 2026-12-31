/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces
import Bolza.PaperSkeleton.BersDraft.CutTopologyClipSegments
import Bolza.PaperSkeleton.BersDraft.CutTopologyTraceEndpoints
import Bolza.PaperSkeleton.BersDraft.CutTopologyRefineSegments
import Mathlib.Basic.Finite.Sigma

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyClippedPolygon

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyDirichletCuffs CutTopologyDirichletLines
open CutTopologyDirichletChambers CutTopologySideEndpointMarks CutTopologySideSubdivision
open CutTopologyPolygonBoundary CutTopologyActiveFaces CutTopologyTraceEndpoints
open CutTopologyClipSegments CutTopologyRefineSegments
open ThinPartNativeDirichlet ThinPartNativeHalfspaces ThinPartCellSides ThinPartBisectorIntersections
open HyperbolicPolygons.Lines
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

private theorem exists_clipped_side_segments (M : SideEndpointMarks A x) (z : ℍ) :
    ∃ B : Set (Plane × Plane), B.Finite ∧
      (⋃ g : sides X.group x, ⋃ p : sideIntervals M g.val,
        weakRegion A x z ∩ segment ℝ (coordinates p.val.1) (coordinates p.val.2)) =
      ⋃ b : B, segment ℝ b.val.1 b.val.2 := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  letI finiteSides : Finite (sides X.group x) := (sides_finite X.group X.disjoint x).to_subtype
  letI finiteIntervals : ∀ g : sides X.group x, Finite (sideIntervals M g.val) :=
    fun g => (sideIntervals_finite M g.val).to_subtype
  let I := Σ g : sides X.group x, sideIntervals M g.val
  letI finiteIndex : Finite I := inferInstance
  obtain ⟨B, hB, he⟩ := exists_clipped_segments (ι := I) (weakRegion_closed A x z)
    (weakRegion_convex A x z) (fun i => coordinates i.2.val.1) (fun i => coordinates i.2.val.2)
  rw [iUnion_sigma] at he
  exact ⟨B, hB, he⟩

private theorem exists_clipped_wall_segments (A : CuffAxes c) (x z : ℍ) :
    ∃ B : Set (Plane × Plane), B.Finite ∧
      (⋃ p : CellWall A x, weakRegion A x z ∩ coordinates '' (cell X.group x ∩ (wall p).carrier)) =
      ⋃ b : B, segment ℝ b.val.1 b.val.2 := by
  letI finiteWalls : Finite (CellWall A x) := (dirichlet_meetingCuffs_finite A x).to_subtype
  have htrace (p : CellWall A x) : ∃ u v : Plane,
      coordinates '' (cell X.group x ∩ (wall p).carrier) = segment ℝ u v := by
    have hn : (cell X.group x ∩ (wall p).carrier).Nonempty := by
      rw [show (wall p).carrier = p.val.2 from meetingLine_carrier p, inter_comm]
      exact p.property.2
    obtain ⟨u, _, v, _, h⟩ := cell_trace_segment X x (wall p) hn
    exact ⟨coordinates u, coordinates v, h⟩
  choose u v he using htrace
  simp only [he]
  exact exists_clipped_segments (weakRegion_closed A x z) (weakRegion_convex A x z) u v

private theorem iUnion_segments_union (B C : Set (Plane × Plane)) :
    (⋃ b : B, segment ℝ b.val.1 b.val.2) ∪ (⋃ b : C, segment ℝ b.val.1 b.val.2) =
    ⋃ b : (B ∪ C : Set (Plane × Plane)), segment ℝ b.val.1 b.val.2 := by
  ext y
  constructor
  · rintro (h | h)
    · obtain ⟨b, hb⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨b.val, Or.inl b.property⟩, hb⟩
    · obtain ⟨b, hb⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨b.val, Or.inr b.property⟩, hb⟩
  · intro h
    obtain ⟨⟨b, hb | hb⟩, hy⟩ := mem_iUnion.mp h
    · exact Or.inl (mem_iUnion.mpr ⟨⟨b, hb⟩, hy⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨b, hb⟩, hy⟩)

/-- A cuff sign region has a finite frontier presentation by clipped
segments and original junctions. A clipped segment may be a point. -/
theorem weakRegion_finite_clipped_boundary (M : SideEndpointMarks A x) {z : ℍ}
    (hz : z ∈ cellWithoutCuffs c x) :
    ∃ (V : Set Plane) (B : Set (Plane × Plane)), V.Finite ∧ B.Finite ∧
      frontier (weakRegion A x z) = V ∪ ⋃ b : B, segment ℝ b.val.1 b.val.2 := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  obtain ⟨B, hB, hside⟩ := exists_clipped_side_segments M z
  obtain ⟨C, hC, hwall⟩ := exists_clipped_wall_segments A x z
  refine ⟨weakRegion A x z ∩ coordinates '' junctions X.group x, B ∪ C, ?_, hB.union hC, ?_⟩
  · exact ((junctions_finite X.group X.disjoint x).image coordinates).subset inter_subset_right
  · rw [weakRegion_frontier_eq M hz, hside, hwall, union_assoc, iUnion_segments_union]

/-- All marked endpoints of the refined boundary use the same finite
vertex set. The prescribed surviving side marks may be included in it. -/
theorem weakRegion_shared_mark_boundary (M : SideEndpointMarks A x) {z : ℍ}
    (hz : z ∈ cellWithoutCuffs c x) (S : Set Plane) (hS : S.Finite)
    (hSf : S ⊆ frontier (weakRegion A x z)) :
    ∃ (W : Set Plane) (R : Set (Plane × Plane)), W.Finite ∧ R.Finite ∧ S ⊆ W ∧
      frontier (weakRegion A x z) = W ∪ (⋃ e : R, segment ℝ e.val.1 e.val.2) ∧
      ∀ e ∈ R, e.1 ∈ W ∧ e.2 ∈ W ∧ e.1 ≠ e.2 ∧
        Disjoint W (openSegment ℝ e.1 e.2) := by
  obtain ⟨V, B, hV, hB, he⟩ := weakRegion_finite_clipped_boundary M hz
  obtain ⟨W, R, hW, hR, hSW, hcov, hend⟩ := exists_shared_mark_refinement hV hB hS hSf he
  refine ⟨W, R, hW, hR, hSW, hcov, ?_⟩
  intro e he'
  obtain ⟨h₁, h₂, hne, hd, _⟩ := hend e he'
  exact ⟨h₁, h₂, hne, hd⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologyClippedPolygon
