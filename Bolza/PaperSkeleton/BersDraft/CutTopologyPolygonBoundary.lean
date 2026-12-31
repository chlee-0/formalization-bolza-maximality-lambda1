/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologySideSubdivision
public import Bolza.PaperSkeleton.BersDraft.CutTopologyFiniteBoundary

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonBoundary

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyDirichletCuffs CutTopologyDirichletLines
open CutTopologyDirichletChambers CutTopologySideEndpointMarks CutTopologySideSubdivision
open CutTopologyFiniteBoundary
open ThinPartNativeHalfspaces ThinPartNativeDirichlet ThinPartCellRadial
open ThinPartBisectorIntersections ThinPartCellSides ThinPartFanTriangles
open MetricPants.LiftedSupports (orientedScore)
open HyperbolicPolygons.Lines HyperbolicPolygons.Hexagon
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

/-- The closed half-space region picked by the signs at the basepoint. -/
def weakRegion (A : CuffAxes c) (x z : ℍ) : Set Plane :=
  coordinateCell X.group x ∩ ⋂ p : CellWall A x, {y | 0 ≤ orientedScore z (wall p) y}

private theorem orientedScore_continuous (z : ℍ) (L : GeodesicLine) :
    Continuous (orientedScore z L) := by
  have h : Continuous (affineScore L) :=
    ((continuous_const.mul continuous_fst).add (continuous_const.mul continuous_snd)).sub continuous_const
  exact continuous_const.mul h

private theorem eq_wall_of_zero {z w : ℍ} {L : GeodesicLine}
    (hz : z ∉ L.carrier) (hw : orientedScore z L (coordinates w) = 0) : w ∈ L.carrier := by
  have hn : affineScore L (coordinates z) ≠ 0 :=
    fun h => hz ((carrier_iff_equation L z).mpr h)
  exact (carrier_iff_equation L w).mpr ((mul_eq_zero.mp hw).resolve_left hn)

private theorem basepoint_off_walls (A : CuffAxes c) (x : ℍ) {z : ℍ}
    (hz : z ∈ cellWithoutCuffs c x) (p : CellWall A x) : z ∉ (wall p).carrier := by
  rw [cellWithoutCuffs_eq A x] at hz
  exact fun h => hz.2 (mem_iUnion.mpr ⟨p, h⟩)

/-- The boundary of the closed sign region is covered by the clipped
finite junctions, marked side segments and clipped cuff traces. -/
theorem weakRegion_frontier_subset (M : SideEndpointMarks A x) {z : ℍ}
    (hz : z ∈ cellWithoutCuffs c x) :
    frontier (weakRegion A x z) ⊆
      ((weakRegion A x z ∩ coordinates '' junctions X.group x) ∪
      (⋃ g : sides X.group x, ⋃ p : sideIntervals M g.val,
        weakRegion A x z ∩ segment ℝ (coordinates p.val.1) (coordinates p.val.2))) ∪
      ⋃ p : CellWall A x, weakRegion A x z ∩ coordinates '' (cell X.group x ∩ (wall p).carrier) := by
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  letI finiteWalls : Finite (CellWall A x) := (dirichlet_meetingCuffs_finite A x).to_subtype
  have hsub := frontier_subset_active (coordinateCell_compact X.group x).isClosed
    (fun p : CellWall A x => orientedScore z (wall p)) (fun p => orientedScore_continuous z (wall p))
  intro y hy
  have h := hsub hy
  rcases h with ⟨hyP, hyfront⟩ | hactive
  · rw [← coordinates_frontier_image, cell_frontier_eq_marked M] at hyfront
    obtain ⟨w, hboundary, rfl⟩ := hyfront
    rcases hboundary with hj | hs
    · exact Or.inl (Or.inl ⟨hyP, mem_image_of_mem _ hj⟩)
    · obtain ⟨g, hg⟩ := mem_iUnion.mp hs
      obtain ⟨p, hp⟩ := mem_iUnion.mp hg
      exact Or.inl (Or.inr (mem_iUnion.mpr ⟨g, mem_iUnion.mpr ⟨p, hyP,
        (spoke_mem_iff _ _ _).mp hp⟩⟩))
  · obtain ⟨p, hyP, hp⟩ := mem_iUnion.mp hactive
    have hyK : y ∈ coordinateCell X.group x := hyP.1
    obtain ⟨w, hcell, rfl⟩ := hyK
    have hwall := eq_wall_of_zero (basepoint_off_walls A x hz p) hp
    exact Or.inr (mem_iUnion.mpr ⟨p, hyP, ⟨w, ⟨hcell, hwall⟩, rfl⟩⟩)

end Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonBoundary
