/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistSlotCounts
import Bolza.PaperSkeleton.BersDraft.CutMeshBaseBoundaryLabel
import Bolza.PaperSkeleton.BersDraft.CutMeshExistEndpoints
import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier
import Bolza.PaperSkeleton.BersDraft.CutTopologyPolygonCollarSign

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistBoundaryStrata

open Set Topology Model Geodesics
open CutMeshBaseBoundaryLabel CutMeshBaseCuffTrace CutMeshClosedFan CutMeshFaceFibres CutMeshFaceSlots
open CutMeshExistCorners CutMeshExistEndpoints CutMeshExistRadialSlots CutMeshExistSlotClosure
open CutMeshFanBases CutMeshPolygonMarks CutMeshRadialSlotImages CutMeshTriangleBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCoreFrontier
open CutTopologyPolygonCollarSign CutTopologyTruncation
open ThinPartFanTriangles
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

/-- Vertex labels are their actual points in the compact cut. -/
def cutVertices (P : MarkedPolygonFamily A D x) : Set X.carrier :=
  range (fun qi : FanFace P × Fin 3 => cornerImage P qi.1 qi.2)

def cuffVertices (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) : Set X.carrier :=
  cutVertices P ∩ boundary D a

/-- A signed boundary edge can be represented by its unique base slot. -/
abbrev CuffBase (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :=
  {q : FanFace P // openSlotImage P q 1 ⊆ boundary D a}

theorem cutVertices_finite (P : MarkedPolygonFamily A D x) : (cutVertices P).Finite := by
  letI faceFinite : Finite (FanFace P) := fanFace_finite P
  exact finite_range _

theorem cuffVertices_finite (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :
    (cuffVertices P a).Finite :=
  (cutVertices_finite P).subset inter_subset_left

theorem cuffBase_finite (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :
    Finite (CuffBase P a) := by
  letI faceFinite : Finite (FanFace P) := fanFace_finite P
  infer_instance

theorem boundaryMap_continuous (D : CuffCollars c) (a : Fin 3 × Bool) :
    Continuous (boundaryMap D a) :=
  (ambientChart_openEmbedding D a.1).continuous.comp (continuous_const.prodMk continuous_id)

theorem signed_boundary_closed (D : CuffCollars c) (a : Fin 3 × Bool) :
    IsClosed (boundary D a) :=
  (isCompact_range (boundaryMap_continuous D a)).isClosed

theorem cuffBase_closed_subset_boundary (P : MarkedPolygonFamily A D x) {a : Fin 3 × Bool}
    (q : CuffBase P a) : closedSlotImage P q.val 1 ⊆ boundary D a := by
  rw [← closure_openSlotImage P q.val 1]
  exact closure_minimal q.property (signed_boundary_closed D a)

theorem cuffBase_first_mem_vertices (P : MarkedPolygonFamily A D x) {a : Fin 3 × Bool}
    (q : CuffBase P a) : cornerImage P q.val 1 ∈ cuffVertices P a := by
  have h : cornerImage P q.val 1 ∈ closedSlotImage P q.val 1 := by
    rw [closedSlotImage_eq_union P q.val 1]
    exact Or.inr (mem_insert _ _)
  exact ⟨mem_range_self (q.val, 1), cuffBase_closed_subset_boundary P q h⟩

theorem cuffBase_last_mem_vertices (P : MarkedPolygonFamily A D x) {a : Fin 3 × Bool}
    (q : CuffBase P a) : cornerImage P q.val 2 ∈ cuffVertices P a := by
  have h : cornerImage P q.val 2 ∈ closedSlotImage P q.val 1 := by
    rw [closedSlotImage_eq_union P q.val 1]
    exact Or.inr (mem_insert_of_mem _ (mem_singleton _))
  exact ⟨mem_range_self (q.val, 2), cuffBase_closed_subset_boundary P q h⟩

theorem openSlot_disjoint_cutVertices (P : MarkedPolygonFamily A D x) (q : FanFace P) (i : Fin 3) :
    Disjoint (openSlotImage P q i) (cutVertices P) := by
  apply Set.disjoint_left.mpr
  rintro _ h ⟨⟨r, j⟩, rfl⟩
  exact cornerImage_not_mem_openSlot P q r i j h

private theorem face_mem_cuff_is_boundary_point (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (u : faceDomain P q) {a : Fin 3 × Bool}
    (hu : closedFaceMap P q u ∈ boundary D a) :
    u.val ∈ faceDomain P q \ interior (faceDomain P q) := by
  refine ⟨u.property, fun h => ?_⟩
  have hp := (closedFaceMap_mem_boundary_union_iff P q u).mp (mem_iUnion.mpr ⟨a, hu⟩)
  exact (projection_mem_cuffComplement_of_coordinates_mem_interior
    (P.center q.1).property.1 (coordinates_mem_regionInterior_of_mem_faceInterior P q h)) hp

private theorem cuff_face_point_in_vertex_or_base (P : MarkedPolygonFamily A D x)
    (q : FanFace P) (u : faceDomain P q) {a : Fin 3 × Bool}
    (hu : closedFaceMap P q u ∈ boundary D a) :
    closedFaceMap P q u ∈ cuffVertices P a ∪ ⋃ r : CuffBase P a, openSlotImage P r.val 1 := by
  have hb := face_mem_cuff_is_boundary_point P q u hu
  rw [faceBoundary_eq_vertices_union_openSlots P q] at hb
  rcases hb with ⟨i, hi⟩ | hs
  · have he : cornerImage P q i = closedFaceMap P q u :=
      congrArg (closedFaceMap P q) (Subtype.ext hi)
    exact Or.inl ⟨⟨(q, i), he⟩, hu⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hs
    have hi1 : i = 1 := by
      by_contra hn
      exact Set.disjoint_left.mp (radialSlot_disjoint_cutBoundary P q i hn)
        ⟨u, hi, rfl⟩ (mem_iUnion.mpr ⟨a, hu⟩)
    subst i
    have hb' : openSlotImage P q 1 ⊆ boundary D a := by
      rintro _ ⟨v, hv, rfl⟩
      exact closedBase_mapsTo_boundary_of_contact P (q := q) (u := u) hi hu
        ((spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hv))
    exact Or.inr (mem_iUnion.mpr ⟨⟨q, hb'⟩, u, hi, rfl⟩)

/-- Each signed cuff is covered by the actual mesh vertices and the
open base occurrences on that cuff. -/
theorem boundary_eq_vertices_union_bases (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :
    boundary D a = cuffVertices P a ∪ ⋃ q : CuffBase P a, openSlotImage P q.val 1 := by
  apply le_antisymm
  · intro y hy
    have hpiece := P.core.boundary_subset_piece a hy
    rw [← closedFaces_cover_piece P (P.core.incident a)] at hpiece
    obtain ⟨q, u, rfl⟩ := mem_iUnion.mp hpiece
    exact cuff_face_point_in_vertex_or_base P q.val u hy
  · exact union_subset inter_subset_right (iUnion_subset fun q => q.property)

theorem cuffVertices_nonempty (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :
    (cuffVertices P a).Nonempty := by
  have h : boundaryMap D a 0 ∈ boundary D a := mem_range_self _
  rw [boundary_eq_vertices_union_bases P a] at h
  rcases h with h | h
  · exact ⟨_, h⟩
  · obtain ⟨q, _⟩ := mem_iUnion.mp h
    exact ⟨_, cuffBase_first_mem_vertices P q⟩

theorem cuffBase_component (P : MarkedPolygonFamily A D x) {a : Fin 3 × Bool}
    (q : CuffBase P a) : P.component q.val.1 = P.core.incident a := by
  by_contra hne
  obtain ⟨y, ⟨u, hu, rfl⟩⟩ := openSlotImage_nonempty P q.val 1
  have hc : closedFaceMap P q.val u ∈ P.core.piece (P.component q.val.1) :=
    P.inPiece q.val.1 (mem_range_self (fanPolygonPoint P q.val u))
  have hb : closedFaceMap P q.val u ∈ P.core.piece (P.core.incident a) := by
    apply P.core.boundary_subset_piece a
    exact q.property ⟨u, hu, rfl⟩
  exact Set.disjoint_left.mp (P.core.piece_disjoint hne) hc hb

end Bolza.PaperSkeleton.BersDraft.CutMeshExistBoundaryStrata
