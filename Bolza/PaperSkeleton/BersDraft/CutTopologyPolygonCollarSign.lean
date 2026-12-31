/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyTubeCoordinates
public import Bolza.PaperSkeleton.BersDraft.CutTopologyActiveFaces
import Bolza.PaperSkeleton.BersDraft.CutTopologyLocalConvexInterior

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonCollarSign

open Set Topology Metric Model Geodesics
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyDirichletCuffs
open CutTopologyDirichletChambers CutTopologyDirichletLines CutTopologyPolygonBoundary CutTopologyActiveFaces
open CutTopologyCutCore CutTopologyHalfPatches CutTopologySignedTubeExtension CutTopologyTubeCoordinates
open CutTopologyLocalConvexInterior
open ThinPartNativeHalfspaces ThinPartNativeDirichlet ThinPartCellRadial
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x : ℍ}

/-- The native interior of a sign region projects to the complement of
all three cuffs. -/
theorem projection_mem_cuffComplement_of_coordinates_mem_interior {z u : ℍ}
    (hz : z ∈ cellWithoutCuffs c x)
    (hu : coordinates u ∈ interior (weakRegion A x z)) :
    X.projection u ∈ cuffComplement c := by
  intro h
  have huP : coordinates u ∈ weakRegion A x z := interior_subset hu
  have huK : u ∈ cell X.group x := (coordinates_mem_cell X.group x u).mp huP.1
  have huL : u ∈ cell X.group x ∩ ⋃ p : CellWall A x, p.val.2 :=
    intersect_cuff_preimage A (cell X.group x) ▸
      (show u ∈ cell X.group x ∩ (X.projection ⁻¹' ⋃ i, range (c i).path) from ⟨huK, h⟩)
  obtain ⟨p, hp⟩ := mem_iUnion.mp huL.2
  have hp' : u ∈ (wall p).carrier := (meetingLine_carrier p).symm ▸ hp
  have hF := cuff_face_subset_frontier hz p
    (show coordinates u ∈ weakRegion A x z ∩ coordinates '' (cell X.group x ∩ (wall p).carrier)
      from ⟨huP, u, ⟨huK, hp'⟩, rfl⟩)
  exact hF.2 hu

/-- Near any point of a polygon that projects into a cuff tube, the
polygon has a single weak collar sign in the tube coordinates. -/
theorem exists_polygon_collar_sign
    (D : CuffCollars c) (i : Fin 3) {z w : ℍ} (hz : z ∈ cellWithoutCuffs c x)
    (hz' : coordinates z ∈ interior (weakRegion A x z))
    (hw : X.projection w ∈ D.tube i) :
    ∃ r > 0, ball (coordinates w) r ⊆ tubeCoordinates D i ∧
      ∃ b : Bool, ∀ y : tubeCoordinates D i,
        y.val ∈ weakRegion A x z ∩ ball (coordinates w) r →
          0 ≤ signedValue b (tubeRadius D i (tubeProjection D i y)) := by
  obtain ⟨r, hr, hrO⟩ := Metric.isOpen_iff.mp (tubeCoordinates_open D i) (coordinates w)
    (show coordinates w ∈ tubeCoordinates D i from mem_image_of_mem coordinates hw)
  let O := tubeCoordinates D i
  let U := (Subtype.val : O → _) ⁻¹' (interior (weakRegion A x z) ∩ ball (coordinates w) r)
  obtain ⟨hpre, hsub⟩ := local_convex_interior (weakRegion_convex A x z) ⟨coordinates z, hz'⟩ hrO
  let F := tubeProjection D i
  have hF : Continuous F := tubeProjection_continuous D i
  have hpre' : IsPreconnected (F '' U) := hpre.image F hF.continuousOn
  have haway (u : D.tube i) (hu : u ∈ F '' U) : u.val ∉ range (c i).path := by
    obtain ⟨y, hy, rfl⟩ := hu
    have hI : coordinates (tubeLift D i y) ∈ interior (weakRegion A x z) :=
      (coordinates_tubeLift D i y).symm ▸ hy.1
    intro h
    have hc : X.projection (tubeLift D i y) ∉ ⋃ j, range (c j).path :=
      projection_mem_cuffComplement_of_coordinates_mem_interior hz hI
    exact hc (mem_iUnion.mpr ⟨i, h⟩)
  obtain ⟨b, hb⟩ := exists_closed_tube_sign D i hpre' haway
  refine ⟨r, hr, hrO, b, ?_⟩
  intro y hy
  have hyU : y ∈ closure U := hsub hy
  exact hb (F y) (image_closure_subset_closure_image (s := U) hF (mem_image_of_mem F hyU))

end Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonCollarSign
