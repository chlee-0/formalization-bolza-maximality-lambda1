/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologySignedTubeExtension
public import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologyTubeCoordinates

open Set Topology Model Geodesics CutTopologyCuffCylinder
open ThinPartNativeHalfspaces ThinPartCellRadial
open ClosedGeodesicsLoops
open ThinPartFermi (Plane)
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

/-- The open coordinate domain of the lifted cuff tube. -/
def tubeCoordinates (A : CuffCollars c) (i : Fin 3) : Set Plane :=
  coordinates '' (X.projection ⁻¹' A.tube i)

theorem tubeCoordinates_open (A : CuffCollars c) (i : Fin 3) : IsOpen (tubeCoordinates A i) :=
  coordinates_openMap _ ((A.openTube i).preimage (projection_continuous X))

theorem tubeCoordinates_in_parabola (A : CuffCollars c) (i : Fin 3) (y : tubeCoordinates A i) :
    y.val.1 ^ 2 < y.val.2 := by
  obtain ⟨w, _, he⟩ := y.property
  exact he ▸ coordinates_domain w

/-- Recover the native point with the specified tube coordinates. -/
def tubeLift (A : CuffCollars c) (i : Fin 3) (y : tubeCoordinates A i) : ℍ :=
  coordinateHomeomorph.symm ⟨y.val, tubeCoordinates_in_parabola A i y⟩

theorem coordinates_tubeLift (A : CuffCollars c) (i : Fin 3) (y : tubeCoordinates A i) :
    coordinates (tubeLift A i y) = y.val :=
  congrArg Subtype.val (coordinateHomeomorph.apply_symm_apply ⟨y.val, tubeCoordinates_in_parabola A i y⟩)

theorem tubeLift_projects_into_tube (A : CuffCollars c) (i : Fin 3) (y : tubeCoordinates A i) :
    X.projection (tubeLift A i y) ∈ A.tube i := by
  obtain ⟨w, hw, he⟩ := y.property
  have he' : w = tubeLift A i y := coordinates_injective (he.trans (coordinates_tubeLift A i y).symm)
  exact he' ▸ hw

/-- Project a point in the lifted tube coordinates into the actual tube. -/
def tubeProjection (A : CuffCollars c) (i : Fin 3) (y : tubeCoordinates A i) : A.tube i :=
  ⟨X.projection (tubeLift A i y), tubeLift_projects_into_tube A i y⟩

theorem tubeProjection_continuous (A : CuffCollars c) (i : Fin 3) :
    Continuous (tubeProjection A i) :=
  ((projection_continuous X).comp (coordinateHomeomorph.symm.continuous.comp
    (continuous_subtypeVal.subtype_mk _))).subtype_mk _

end Bolza.PaperSkeleton.BersDraft.CutTopologyTubeCoordinates
