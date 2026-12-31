/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceLabels
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinementPartition
import Bolza.PaperSkeleton.BersDraft.CutMeshGlobalFaceIncidence

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaces

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshPolygonMarks CutMeshFanCoverage CutMeshFaceFibres
open CutMeshExistPieceLabels CutMeshGlobalFaceIncidence
open CutMeshEqualityPantsNativeRefinement CutMeshEqualityPantsNativeFineFan
open CutMeshExistRefinementPartition
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore
open ThinPartTriangleSquare
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

/-- A refined face retains its parent face in the actual compact piece. -/
abbrev RefinedFace (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ) :=
  Σ q : PieceFace P k, (fanTriangle P q.val).descendants n

variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n : ℕ}

theorem refinedFace_finite (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ) :
    Finite (RefinedFace P k n) := by
  letI parentsFinite : Finite (PieceFace P k) := pieceFace_finite P k
  letI childrenFinite (q : PieceFace P k) : Finite ((fanTriangle P q.val).descendants n) :=
    (NativeTriangle.descendants_finite n _).to_subtype
  infer_instance

theorem refinedFace_det_ne (s : RefinedFace P k n) :
    determinant s.2.val.x s.2.val.y s.2.val.z ≠ 0 :=
  NativeTriangle.descendant_det_ne (fanTriangle_determinant_ne P s.1.val.1 s.1.val.2) s.2.property

theorem refinedFace_region_subset (s : RefinedFace P k n) : s.2.val.region ⊆ faceDomain P s.1.val :=
  NativeTriangle.descendant_region_subset s.2.property

def parentPoint (s : RefinedFace P k n) (u : s.2.val.region) : faceDomain P s.1.val :=
  ⟨u.val, refinedFace_region_subset s u.property⟩

/-- The original closed face map restricted to an actual descendant. -/
def refinedFaceMap (s : RefinedFace P k n) : C(s.2.val.region, P.core.piece k) where
  toFun u := ⟨closedFaceMap P s.1.val (parentPoint s u),
    closedFaceMap_mem_piece P s.1 (parentPoint s u)⟩
  continuous_toFun := ((closedFaceMap_continuous P s.1.val).comp
    (continuous_subtypeVal.subtype_mk _)).subtype_mk _

def refinedOpen (s : RefinedFace P k n) : Set s.2.val.region :=
  Subtype.val ⁻¹' interior s.2.val.region

theorem refinedFace_open_fiber (s : RefinedFace P k n) {u : s.2.val.region}
    (hu : u ∈ refinedOpen s) (v : s.2.val.region)
    (he : refinedFaceMap s u = refinedFaceMap s v) : u = v := by
  have hp : (parentPoint s u).val ∈ interior (faceDomain P s.1.val) :=
    interior_mono (refinedFace_region_subset s) hu
  exact Subtype.ext (faceLift_eq_of_interior_contact P
    (u := parentPoint s u) (v := parentPoint s v) hp (congrArg Subtype.val he))

private theorem lifts_disjoint (P : MarkedPolygonFamily A D o) {k : Fin P.core.count}
    {n : ℕ} (q : PieceFace P k)
    {s t : (fanTriangle P q.val).descendants n} (hne : s ≠ t) :
    Disjoint (interior s.val.region) (interior t.val.region) :=
  descendant_interiors_disjoint n (fanTriangle P q.val)
    (fanTriangle_determinant_ne P q.val.1 q.val.2) s.property t.property
    (fun h => hne (Subtype.ext h))

theorem refinedFace_open_disjoint (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ) :
    Pairwise (fun s t : RefinedFace P k n =>
      Disjoint (refinedFaceMap s '' refinedOpen s) (refinedFaceMap t '' refinedOpen t)) := by
  rintro ⟨q, s⟩ ⟨r, t⟩ hne
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, he⟩
  let S : RefinedFace P k n := ⟨q, s⟩
  let T : RefinedFace P k n := ⟨r, t⟩
  have hm : (parentPoint S u).val ∈ interior (faceDomain P q.val) :=
    interior_mono (refinedFace_region_subset S) hu
  have hc : closedFaceMap P q.val (parentPoint S u) = closedFaceMap P r.val (parentPoint T v) :=
    (congrArg Subtype.val he).symm
  have hqr : q = r := Subtype.ext (face_eq_of_interior_contact P hm hc)
  have huv : u.val = v.val := faceLift_eq_of_interior_contact P hm hc
  subst r
  have hst : s ≠ t := fun h => hne (congrArg (Sigma.mk q) h)
  have hv' : v.val ∈ interior t.val.region := hv
  rw [← huv] at hv'
  exact Set.disjoint_left.mp (lifts_disjoint P q hst) hu hv'

theorem refinedFaces_cover_piece (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) (n : ℕ) :
    (⋃ s : RefinedFace P k n, range (refinedFaceMap s)) = univ := by
  apply eq_univ_iff_forall.mpr
  intro y
  have hy := (closedFaces_cover_piece P k).symm.le y.property
  obtain ⟨q, u, hu⟩ := mem_iUnion.mp hy
  have hz := (fine_fan_cover P q.val n).symm.le u.property
  obtain ⟨s, hs⟩ := mem_iUnion.mp hz
  exact mem_iUnion.mpr ⟨⟨q, s⟩, ⟨u.val, hs⟩, Subtype.ext hu⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaces
