/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyClosedPolygonFamily
public import Bolza.PaperSkeleton.BersDraft.CutTopologyMarkedCellRefinement

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshPolygonMarks

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCellRegions
open CutTopologyPolygonBoundary CutTopologyPolygonClosedMap CutTopologySideEndpointMarks
open CutTopologyMarkedCellRefinement ThinPartNativeHalfspaces ThinPartNativeDirichlet
open ThinPartBisectorMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

/-- The same finite set of marks is used on all closed polygons of the
chosen compatible core, before assigning edges and vertices to their images. -/
structure MarkedPolygonFamily (A : CuffAxes c) (D : CuffCollars c) (x : ℍ) where
  core : CutCore D
  compatible : HasClosedHalfFormula core
  center : regions A x → centers A x
  region_eq : ∀ R, weakRegion A x (center R).val = R.val
  closedMap : ∀ R, ClosedMap (A := A) core (center R).property.1
  component : regions A x → Fin core.count
  inPiece : ∀ R, range (closedMap R).map ⊆ core.piece (component R)
  marks : Set ℍ
  marksFinite : marks.Finite
  marksInCell : marks ⊆ cell X.group x
  pairedMarks : ∀ g : X.group, (g : ℍ ≃ᵢ ℍ).symm '' (marks ∩ cellOverlap X.group x g) =
    marks ∩ cellOverlap X.group x g⁻¹
  frontier_eq : ∀ R : regions A x,
    frontier R.val = ⋃ e : markedSegments (coordinates '' marks) R.val, segment ℝ e.val.1 e.val.2

theorem exists_markedPolygonFamily (A : CuffAxes c) (D : CuffCollars c) (x : ℍ) :
    Nonempty (MarkedPolygonFamily A D x) := by
  obtain ⟨C, hC, z, hz, F, k, hk⟩ :=
    CutTopologyClosedPolygonFamily.exists_closedPolygonFamily A D x
  obtain ⟨M⟩ := exists_sideEndpointMarks A x
  obtain ⟨W, hW, hcell, hpair, hfrontier⟩ := exists_common_marked_refinement M
  exact ⟨⟨C, hC, z, hz, F, k, hk, W, hW, hcell, hpair, hfrontier⟩⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshPolygonMarks
