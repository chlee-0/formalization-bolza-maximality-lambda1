/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistCorners
public import Bolza.PaperSkeleton.BersDraft.CutMeshRadialSlotImages
import Bolza.PaperSkeleton.BersDraft.CutMeshBaseDeckOverlap
import Bolza.PaperSkeleton.BersDraft.CutMeshRegionInterior
import Bolza.PaperSkeleton.Straightening.Simplicity
import Bolza.ThinPartCellGluing
import Mathlib.Tactic.FinCases

@[expose] public section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseVertices

open Set Topology Model Geodesics
open CutMeshBaseDeckOverlap CutMeshClosedFan CutMeshExistCorners CutMeshFaceFibres
open CutMeshFanBases CutMeshPolygonMarks CutMeshRadialSlotImages CutMeshRegionInterior CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyPolygonBoundary
open Straightening.Simplicity ThinPartBisectorMeasure ThinPartCellGluing
open ThinPartCellRadial ThinPartEmbeddedCollar ThinPartNativeDirichlet ThinPartNativeHalfspaces
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- A marked point in one closed polygon stays marked if its cut image
agrees with a point in another closed polygon. -/
private theorem marks_of_cut_contact (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hv : v.val ∈ P.marks) (he : closedFaceMap P r v = closedFaceMap P q u) :
    u.val ∈ P.marks := by
  obtain ⟨g, hg⟩ := ((closedFaceMap_eq_iff_deck_and_boundary P r q v u).mp he).1
  let k : X.group := g⁻¹
  have hkv : (k : ℍ ≃ᵢ ℍ).symm v.val = u.val := hg
  have huv : (k : ℍ ≃ᵢ ℍ) u.val = v.val := by
    rw [← hkv]
    exact (k : ℍ ≃ᵢ ℍ).apply_symm_apply v.val
  have hvE : v.val ∈ cellOverlap X.group x k :=
    ⟨faceLift_mem_cell P r v, u.val, faceLift_mem_cell P q u, huv⟩
  have h : u.val ∈ (k : ℍ ≃ᵢ ℍ).symm '' (P.marks ∩ cellOverlap X.group x k) :=
    ⟨v.val, ⟨hv, hvE⟩, hkv⟩
  rw [P.pairedMarks k] at h
  exact h.1

private theorem base_ne_marked_image (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q} {v : faceDomain P r}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2)) (hv : v.val ∈ P.marks)
    (he : closedFaceMap P q u = closedFaceMap P r v) : False :=
  Set.disjoint_left.mp (base_marks P q).2.2.2 (marks_of_cut_contact P hv he.symm) hu

private theorem center_contact_eq_lift (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q}
    (he : closedFaceMap P r (cornerPoint P r 0) = closedFaceMap P q u) :
    (P.center r.1).val = u.val := by
  let v := cornerPoint P r 0
  have hv : v.val ∈ interior (cell X.group x) :=
    (coordinates_mem_interior X.group x v.val).mp
      (interior_mono inter_subset_left (P.center r.1).property.2)
  have hp : X.projection v.val = X.projection u.val :=
    (projection_eq_iff_deck X v.val u.val).mpr
      ((closedFaceMap_eq_iff_deck_and_boundary P r q v u).mp he).1
  have ha : ambientProjection X.group v.val = ambientProjection X.group u.val :=
    X.quotient.injective ((X.projection_eq v.val).trans (hp.trans (X.projection_eq u.val).symm))
  exact (interior_fiber_unique X.group X.disjoint x v.val u.val hv (faceLift_mem_cell P q u) ha).symm

private theorem base_ne_center_image (P : MarkedPolygonFamily A D x)
    {q r : FanFace P} {u : faceDomain P q}
    (hu : u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2))
    (he : closedFaceMap P q u = cornerImage P r 0) : False := by
  have hEq := center_contact_eq_lift P he.symm
  have hI : coordinates u.val ∈ interior (weakRegion A x (P.center r.1).val) := by
    rw [← hEq]
    exact (P.center r.1).property.2
  have hR := weakRegion_eq_of_interior_contact (P.center r.1).property.1
    (P.center q.1).property.1 hI (faceDomain_subset P q u.property)
  have hF : coordinates u.val ∈ frontier (weakRegion A x (P.center q.1).val) := by
    rw [P.region_eq q.1]
    exact (base_spec q.2).2.2.2.2.1 (openSegment_subset_segment ℝ _ _ hu)
  apply hF.2
  rwa [hR] at hI

/-- No corner of any fan face represents an interior point of a marked
base in the cut. -/
theorem cornerImage_not_mem_openBase (P : MarkedPolygonFamily A D x)
    (q r : FanFace P) (j : Fin 3) : cornerImage P r j ∉ openSlotImage P q 1 := by
  rintro ⟨u, hu, he⟩
  change u.val ∈ openSpoke (baseLeft q.2) (baseRight q.2) at hu
  fin_cases j
  · exact base_ne_center_image P hu he
  · exact base_ne_marked_image P (v := cornerPoint P r 1) hu (base_marks P r).1 he
  · exact base_ne_marked_image P (v := cornerPoint P r 2) hu (base_marks P r).2.1 he

end Bolza.PaperSkeleton.BersDraft.CutMeshExistBaseVertices
