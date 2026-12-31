/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.TorusTwoHoledCutClippedSidePatches
public import Bolza.TorusTwoHoledCutSignedExtension
public import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonInteriorDomain
import Bolza.PaperSkeleton.BersDraft.CutTopologyLocalConvexInterior
import Bolza.PaperSkeleton.ClosedGeodesicsLoops
import Bolza.ThinPartCellRadial

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.TorusTwoHoledCutPolygonSigns

open Set Metric Topology PaperSkeleton.Model PaperSkeleton.Geodesics
open PaperSkeleton.BersDraft
open CutTopologyCellRegions CutTopologyPolygonBoundary CutTopologyActiveFaces
open CutTopologyPolygonInteriorDomain CutTopologyPolygonCollarSign CutTopologyLocalConvexInterior
open CutTopologyHalfPatches (signedValue)
open ThinPartNativeHalfspaces ThinPartCellRadial
open ThinPartFermi (Plane)
open TorusTwoHoledCutIndexedCore TorusTwoHoledCutMarkedClipping TorusTwoHoledCutSignedExtension
open scoped UpperHalfPlane

variable {X : Surface} {n : ℕ} {c : Fin n → SimpleGeodesic X} {o : ℍ}

abbrev Polygon (P : MarkedClipping c o) (R : regions P.axes o) :=
  weakRegion P.axes o (P.center R).val

/-- Open signed chart on a clipped polygon. Its radius is allowed to
vanish on the portion of the relevant cuff in the polygon frontier. -/
structure SignedPatch (A : Collars c) (P : MarkedClipping c o) (R : regions P.axes o) where
  cuff : Fin n
  sign : Bool
  domain : Set (Polygon P R)
  open_domain : IsOpen domain
  inTube : ∀ p : domain, polygonProjection p.val ∈ A.tube cuff
  nonnegative : ∀ p : domain,
    0 ≤ signedValue sign (radius A cuff ⟨polygonProjection p.val, inTube p⟩)

private def tubeCoordinates (A : Collars c) (i : Fin n) : Set Plane :=
  coordinates '' (X.projection ⁻¹' A.tube i)

private theorem in_parabola (A : Collars c) (i : Fin n) (y : tubeCoordinates A i) :
    y.val.1 ^ 2 < y.val.2 := by
  obtain ⟨w, _, hw⟩ := y.property
  exact hw ▸ coordinates_domain w

private def liftTube (A : Collars c) (i : Fin n) (y : tubeCoordinates A i) : ℍ :=
  coordinateHomeomorph.symm ⟨y.val, in_parabola A i y⟩

private theorem liftTube_coordinates (A : Collars c) (i : Fin n) (y : tubeCoordinates A i) :
    coordinates (liftTube A i y) = y.val :=
  congrArg Subtype.val (coordinateHomeomorph.apply_symm_apply _)

private def projectTube (A : Collars c) (i : Fin n) (y : tubeCoordinates A i) : A.tube i :=
  ⟨X.projection (liftTube A i y), by
    obtain ⟨w, hw, he⟩ := y.property
    have he' : w = liftTube A i y := coordinates_injective (he.trans (liftTube_coordinates A i y).symm)
    exact he' ▸ hw⟩

private theorem projectTube_continuous (A : Collars c) (i : Fin n) :
    Continuous (projectTube A i) :=
  ((PaperSkeleton.ClosedGeodesicsLoops.projection_continuous X).comp
    (coordinateHomeomorph.symm.continuous.comp (continuous_subtypeVal.subtype_mk _))).subtype_mk _

private theorem local_sign (A : Collars c) (i : Fin n) (P : MarkedClipping c o) (R : regions P.axes o)
    {w : Plane} {r : ℝ} (hball : ball w r ⊆ tubeCoordinates A i) :
    ∃ b : Bool, ∀ y : tubeCoordinates A i, y.val ∈ Polygon P R ∩ ball w r →
      0 ≤ signedValue b (radius A i (projectTube A i y)) := by
  let U := (Subtype.val : tubeCoordinates A i → Plane) ⁻¹' (interior (Polygon P R) ∩ ball w r)
  obtain ⟨hpre, hdense⟩ := local_convex_interior
    (weakRegion_convex P.axes o (P.center R).val) ⟨_, (P.center R).property.2⟩ hball
  let F := radius A i ∘ projectTube A i
  have hF : Continuous F := (radius_continuous A i).comp (projectTube_continuous A i)
  have hn (y : tubeCoordinates A i) (hy : y ∈ U) : F y ≠ 0 := by
    intro hz
    have haway := projection_mem_cuffComplement_of_coordinates_mem_interior
      (A := P.axes) (P.center R).property.1 (u := liftTube A i y) (by
        rw [liftTube_coordinates]
        exact hy.1)
    change X.projection (liftTube A i y) ∉ ⋃ j, range ((c ∘ P.index) j).path at haway
    rw [cuff_trace_eq P] at haway
    exact haway (mem_iUnion.mpr ⟨i, (radius_zero_iff A i _).mp hz⟩)
  rcases hpre.mapsTo_Ioi_or_Iio hF.continuousOn hn with h | h
  · refine ⟨true, fun y hy => ?_⟩
    exact closure_minimal (fun z hz => (show 0 < F z from h hz).le)
      (isClosed_le continuous_const hF) (hdense hy)
  · refine ⟨false, fun y hy => ?_⟩
    exact closure_minimal (fun z hz => neg_nonneg.mpr (show F z < 0 from h hz).le)
      (isClosed_le continuous_const hF.neg) (hdense hy)

/-- Construct a signed collar patch near any point of a clipped polygon
whose projection lies in the actual tube. -/
theorem exists_signed_patch (A : Collars c) (i : Fin n) (P : MarkedClipping c o)
    (R : regions P.axes o) (p : Polygon P R) (hp : polygonProjection p ∈ A.tube i) :
    ∃ Q : SignedPatch A P R, Q.cuff = i ∧ p ∈ Q.domain := by
  have ho : IsOpen (tubeCoordinates A i) :=
    coordinates_openMap _ ((A.openTube i).preimage
      (PaperSkeleton.ClosedGeodesicsLoops.projection_continuous X))
  have hp' : p.val ∈ tubeCoordinates A i := ⟨polygonLift p, hp, coordinates_polygonLift p⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp ho p.val hp'
  obtain ⟨b, hb⟩ := local_sign A i P R hball
  let U : Set (Polygon P R) := Subtype.val ⁻¹' ball p.val r
  let v (s : U) : tubeCoordinates A i := ⟨s.val.val, hball s.property⟩
  have he (s : U) : liftTube A i (v s) = polygonLift s.val :=
    coordinates_injective ((liftTube_coordinates A i (v s)).trans (coordinates_polygonLift s.val).symm)
  have hTube (s : U) : polygonProjection s.val ∈ A.tube i := by
    have hm := (projectTube A i (v s)).property
    change X.projection (liftTube A i (v s)) ∈ A.tube i at hm
    rw [he s] at hm
    exact hm
  have hsign (s : U) : 0 ≤ signedValue b (radius A i ⟨polygonProjection s.val, hTube s⟩) := by
    have hm : projectTube A i (v s) = ⟨polygonProjection s.val, hTube s⟩ :=
      Subtype.ext (congrArg X.projection (he s))
    rw [← hm]
    exact hb (v s) ⟨s.val.property, s.property⟩
  exact ⟨⟨i, b, U, isOpen_ball.preimage continuous_subtypeVal, hTube, hsign⟩, rfl, mem_ball_self hr⟩

end Bolza.TorusTwoHoledCutPolygonSigns
