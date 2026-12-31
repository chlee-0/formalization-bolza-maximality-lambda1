/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFaceSlots
public import Bolza.PaperSkeleton.BersDraft.CutMeshFaceFibres

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCorners

open Set Model Geodesics
open CutMeshClosedFan CutMeshFaceFibres CutMeshFaceSlots CutMeshPolygonMarks
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open ThinPartFanTriangles
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

theorem faceSlot_subset_faceDomain (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (i : Fin 3) : faceSlot P q i ⊆ faceDomain P q := by
  intro u hu
  exact ((faceBoundary_eq_iUnion_slots P q).symm.le (mem_iUnion.mpr ⟨i, hu⟩)).1

/-- The point of the closed parameter triangle at a corner. -/
def cornerPoint (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) : faceDomain P q :=
  ⟨faceCorner P q i, faceSlot_subset_faceDomain P q i
    ((spoke_mem_iff _ _ _).mpr (left_mem_segment ℝ _ _))⟩

/-- The actual vertex in the cut represented by a corner occurrence. -/
def cornerImage (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) : X.carrier :=
  closedFaceMap P q (cornerPoint P q i)

theorem cornerImage_eq_iff_deck_and_boundary (P : MarkedPolygonFamily A D x)
    (q r : FanFace P) (i j : Fin 3) :
    cornerImage P q i = cornerImage P r j ↔
      (∃ g : X.group, (g : ℍ ≃ᵢ ℍ) (faceCorner P q i) = faceCorner P r j) ∧
      (∀ a : Fin 3 × Bool, cornerImage P q i ∈ boundary D a ↔
        cornerImage P r j ∈ boundary D a) :=
  closedFaceMap_eq_iff_deck_and_boundary P q r (cornerPoint P q i) (cornerPoint P r j)

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCorners
