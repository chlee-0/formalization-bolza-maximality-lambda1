/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonCollarSign
import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonInteriorDomain

open Set Topology Model Geodesics
open CutTopologyCuffAxes CutTopologyDirichletChambers CutTopologyPolygonBoundary
open CutTopologyActiveFaces CutTopologyCutCore CutTopologyPolygonCollarSign
open ThinPartNativeHalfspaces ThinPartCellRadial ClosedGeodesicsLoops
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X} {A : CuffAxes c} {x z : ℍ}

def interiorDomain (A : CuffAxes c) (x z : ℍ) : Set (weakRegion A x z) :=
  Subtype.val ⁻¹' interior (weakRegion A x z)

theorem interiorDomain_dense (hz : coordinates z ∈ interior (weakRegion A x z)) :
    Dense (interiorDomain A x z) := by
  intro p
  apply closure_subtype.mpr
  have he : Subtype.val '' interiorDomain A x z = interior (weakRegion A x z) :=
    image_preimage_eq_of_subset (fun y hy => ⟨⟨y, interior_subset hy⟩, rfl⟩)
  rw [he, (weakRegion_convex A x z).closure_interior_eq_closure_of_nonempty_interior ⟨_, hz⟩]
  exact subset_closure p.property

theorem interiorDomain_preconnected :
    IsPreconnected (interiorDomain A x z) := by
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  have he : Subtype.val '' interiorDomain A x z = interior (weakRegion A x z) :=
    image_preimage_eq_of_subset (fun y hy => ⟨⟨y, interior_subset hy⟩, rfl⟩)
  rw [he]
  exact (weakRegion_convex A x z).interior.isPreconnected

def polygonLift (p : weakRegion A x z) : ℍ :=
  coordinateHomeomorph.symm ⟨p.val, by
    obtain ⟨w, _, hw⟩ := p.property.1
    exact hw ▸ coordinates_domain w⟩

theorem coordinates_polygonLift (p : weakRegion A x z) :
    coordinates (polygonLift p) = p.val :=
  congrArg Subtype.val (coordinateHomeomorph.apply_symm_apply _)

theorem polygonLift_continuous : Continuous (polygonLift (A := A) (x := x) (z := z)) :=
  coordinateHomeomorph.symm.continuous.comp (continuous_subtypeVal.subtype_mk _)

def polygonProjection (p : weakRegion A x z) : X.carrier := X.projection (polygonLift p)

theorem polygonProjection_continuous :
    Continuous (polygonProjection (A := A) (x := x) (z := z)) :=
  (projection_continuous X).comp polygonLift_continuous

theorem polygonProjection_mem_complement (hz : z ∈ cellWithoutCuffs c x)
    (p : interiorDomain A x z) : polygonProjection p.val ∈ cuffComplement c := by
  apply projection_mem_cuffComplement_of_coordinates_mem_interior (A := A) hz
  rw [coordinates_polygonLift p.val]
  exact p.property

end Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonInteriorDomain
