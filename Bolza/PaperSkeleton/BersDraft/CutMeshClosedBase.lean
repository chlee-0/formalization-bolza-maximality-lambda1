/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFaceSlots
import Bolza.ThinPartCellRadial

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshClosedBase

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshFaceSlots CutMeshFanBases CutMeshPolygonMarks CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder
open ThinPartCellRadial ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartFanTriangles
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem base_subset_faceDomain (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    spoke (baseLeft q.2) (baseRight q.2) ⊆ faceDomain P q :=
  baseSpoke_subset_triangle _ _ _

theorem openBase_subset_faceDomain (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    openSpoke (baseLeft q.2) (baseRight q.2) ⊆ faceDomain P q := by
  intro y hy
  exact base_subset_faceDomain P q ((spoke_mem_iff _ _ _).mpr
    (openSegment_subset_segment ℝ _ _ hy))

/-- The image of the entire closed base in the cut is preconnected. -/
theorem closedBaseImage_preconnected (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    IsPreconnected (closedFaceMap P q '' (Subtype.val ⁻¹' spoke (baseLeft q.2) (baseRight q.2))) := by
  have hc : IsInducing (coordinates : ℍ → _) :=
    IsInducing.subtypeVal.comp coordinateHomeomorph.isInducing
  have hSp : IsPreconnected (spoke (baseLeft q.2) (baseRight q.2)) := by
    apply hc.isPreconnected_image.mp
    rw [coordinates_spoke]
    exact (show Convex ℝ (segment ℝ (coordinates (baseLeft q.2))
      (coordinates (baseRight q.2))) from convex_segment _ _).isPreconnected
  have hpre : IsPreconnected (Subtype.val ⁻¹' spoke (baseLeft q.2) (baseRight q.2) :
      Set (faceDomain P q)) := by
    apply IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset (fun z hz =>
      ⟨⟨z, base_subset_faceDomain P q hz⟩, rfl⟩)]
    exact hSp
  exact hpre.image (closedFaceMap P q) (closedFaceMap_continuous P q).continuousOn

end Bolza.PaperSkeleton.BersDraft.CutMeshClosedBase
