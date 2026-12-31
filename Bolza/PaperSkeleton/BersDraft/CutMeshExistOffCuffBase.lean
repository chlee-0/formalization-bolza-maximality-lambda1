/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseFrontier
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseRegular
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseRegions
import Bolza.PaperSkeleton.BersDraft.CutTopologyFrontierSpokeSupport

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistOffCuffBase

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshExistBaseFrontier CutMeshExistBaseRegions CutMeshExistBaseRegular
open CutMeshFanBases CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyCellRegions CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open CutTopologyDirichletChambers CutTopologyFrontierSpokeSupport
open ThinPartCellRadial ThinPartNativeDirichlet ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem openBase_offCuff_mem_cell_frontier (P : MarkedPolygonFamily A D x) (q : FanFace P)
    {w : ℍ} (hw : w ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (ho : X.projection w ∈ cuffComplement c) : w ∈ frontier (cell X.group x) := by
  have hw' : w ∈ cellWithoutCuffs c x := ⟨openBase_mem_cell P q hw, ho⟩
  rw [cellWithoutCuffs_eq A x] at hw'
  have hF := openBase_mem_region_frontier P q hw
  rw [← P.region_eq q.1] at hF
  exact mem_cell_frontier_of_region_frontier (P.center q.1).property.1 hF hw'.2

private theorem exists_region_of_mem_cell (P : MarkedPolygonFamily A D x)
    {w : ℍ} (hw : w ∈ cell X.group x) : ∃ R : regions A x, coordinates w ∈ R.val := by
  have hm := (coordinates_mem_cell X.group x w).mpr hw
  rw [← regions_cover A x] at hm
  exact mem_iUnion.mp hm

/-- An unmarked Dirichlet frontier point away from the cuffs belongs to
the interior of exactly one marked base at that native lift. -/
theorem existsUnique_face_of_offCuff_frontier (P : MarkedPolygonFamily A D x)
    {w : ℍ} (hw : w ∈ cell X.group x) (hF : w ∈ frontier (cell X.group x))
    (hm : w ∉ P.marks) (ho : X.projection w ∈ cuffComplement c) :
    ∃! q : FanFace P, w ∈ openSpoke (baseLeft q.2) (baseRight q.2) := by
  obtain ⟨R, hR⟩ := exists_region_of_mem_cell P hw
  have hF' : coordinates w ∈ frontier R.val := by
    refine ⟨subset_closure hR, fun hi => ?_⟩
    rw [← P.region_eq R] at hi
    exact hF.2 ((coordinates_mem_interior X.group x w).mp (interior_mono inter_subset_left hi))
  obtain ⟨q, hq, huniq⟩ := existsUnique_base_of_unmarked_frontier P R hF' hm
  refine ⟨⟨R, q⟩, hq, ?_⟩
  rintro ⟨S, r⟩ hr
  have he := region_eq_of_offCuffs_contact P S R ⟨hw, ho⟩
    (openBase_mem_region P ⟨S, r⟩ hr) hR
  subst S
  exact congrArg (Sigma.mk R) (huniq r hr)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistOffCuffBase
