/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshFanCoverage
public import Bolza.PaperSkeleton.BersDraft.CutMeshPolygonQuotient

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshClosedFan

open Set Topology Model Geodesics
open CutMeshFanBases CutMeshFanCoverage CutMeshPolygonCover CutMeshPolygonMarks CutMeshPolygonQuotient
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCellRegions
open CutTopologyPolygonBoundary CutTopologyPolygonClosedMap CutTopologyPolygonInteriorDomain
open CutTopologyTruncation
open ThinPartNativeHalfspaces ThinPartFanTriangles
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- A face copy is one triangle of one closed marked polygon. -/
abbrev FanFace (P : MarkedPolygonFamily A D x) :=
  Σ R : regions A x, fanBases P.marks R.val

theorem fanFace_finite (P : MarkedPolygonFamily A D x) : Finite (FanFace P) := by
  letI regionsFinite : Finite (regions A x) := (regions_finite A x).to_subtype
  letI basesFinite : ∀ R : regions A x, Finite (fanBases P.marks R.val) :=
    fun R => (fanBases_finite P.marksFinite R.val).to_subtype
  infer_instance

def faceDomain (P : MarkedPolygonFamily A D x) (q : FanFace P) : Set ℍ :=
  triangle (P.center q.1).val (baseLeft q.2) (baseRight q.2)

theorem faceDomain_subset (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    faceDomain P q ⊆ coordinates ⁻¹' weakRegion A x (P.center q.1).val := by
  intro u hu
  have h : coordinates u ∈ q.1.val :=
    (native_eq_fanTriangles P q.1).symm.le (mem_iUnion.mpr ⟨q.2, hu⟩)
  exact (P.region_eq q.1).symm.le h

def fanPolygonPoint (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (u : faceDomain P q) : weakRegion A x (P.center q.1).val :=
  ⟨coordinates u.val, faceDomain_subset P q u.property⟩

/-- Restrict the closed polygon map to a face of its fan. -/
def closedFaceMap (P : MarkedPolygonFamily A D x) (q : FanFace P)
    (u : faceDomain P q) : X.carrier :=
  (P.closedMap q.1).map (fanPolygonPoint P q u)

theorem closedFaceMap_continuous (P : MarkedPolygonFamily A D x) (q : FanFace P) :
    Continuous (closedFaceMap P q) :=
  (P.closedMap q.1).continuous_map.comp
    ((coordinates_continuous.comp continuous_subtypeVal).subtype_mk _)

private theorem polygonPoint_mem_closedFace (P : MarkedPolygonFamily A D x) (R : regions A x)
    (p : weakRegion A x (P.center R).val) :
    ∃ i : fanBases P.marks R.val, (P.closedMap R).map p ∈ range (closedFaceMap P ⟨R, i⟩) := by
  have hp : polygonLift p ∈ coordinates ⁻¹' R.val := by
    change coordinates (polygonLift p) ∈ R.val
    rw [coordinates_polygonLift p]
    exact (P.region_eq R).le p.property
  rw [native_eq_fanTriangles P R] at hp
  obtain ⟨i, hi⟩ := mem_iUnion.mp hp
  let q : FanFace P := ⟨R, i⟩
  let u : faceDomain P q := ⟨polygonLift p, hi⟩
  have he : fanPolygonPoint P q u = p := Subtype.ext (coordinates_polygonLift p)
  exact ⟨i, u, congrArg (P.closedMap R).map he⟩

/-- The finite closed face copies for one component cover its actual
compact piece. The copies retain their polygon and base labels. -/
theorem closedFaces_cover_piece (P : MarkedPolygonFamily A D x) (j : Fin P.core.count) :
    (⋃ q : {q : FanFace P // P.component q.1 = j}, range (closedFaceMap P q.val)) =
      P.core.piece j := by
  apply le_antisymm
  · apply iUnion_subset
    rintro ⟨q, hq⟩ _ ⟨u, rfl⟩
    have h := P.inPiece q.1 (mem_range_self (fanPolygonPoint P q u))
    rw [hq] at h
    exact h
  · intro y hy
    rw [← polygonUnion_eq_piece P.center P.region_eq P.closedMap P.component P.inPiece j] at hy
    obtain ⟨⟨R, hR⟩, p, rfl⟩ := mem_iUnion.mp hy
    obtain ⟨i, hi⟩ := polygonPoint_mem_closedFace P R p
    exact mem_iUnion.mpr ⟨⟨⟨R, i⟩, hR⟩, hi⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshClosedFan
