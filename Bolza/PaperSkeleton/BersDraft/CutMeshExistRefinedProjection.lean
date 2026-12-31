/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaces
public import Bolza.PaperSkeleton.BersDraft.CutTopologyCutPieces
import all Bolza.PaperSkeleton.BersDraft.CutTopologyCutPieces
import Bolza.PaperSkeleton.BersDraft.CutMeshPolygonFibres
import Bolza.PaperSkeleton.BersDraft.CutTopologyCoreFrontier
import Bolza.PaperSkeleton.BersDraft.CutTopologySignedEdgeCopies

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedProjection

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshPolygonMarks CutMeshFaceFibres CutMeshPolygonFibres
open CutMeshExistRefinedFaces CutMeshEqualityPantsNativeRefinement
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyCutPieces
open CutTopologyCoreFrontier CutTopologyTruncation CutTopologySignedEdgeCopies
open CutTopologyPolygonClosedMap CutTopologyPolygonBoundary CutTopologyPolygonInteriorDomain
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}

private theorem polygonProjection_eq (P : MarkedPolygonFamily A D o) (q : FanFace P)
    (u : faceDomain P q) : polygonProjection (fanPolygonPoint P q u) = X.projection u.val :=
  congrArg X.projection (polygonLift_fanPolygonPoint P q u)

theorem faceMap_offCuff (P : MarkedPolygonFamily A D o) (q : FanFace P)
    (u : faceDomain P q) (h : X.projection u.val ∈ cuffComplement c) :
    closedFaceMap P q u = (P.core.compression ⟨X.projection u.val, h⟩).val := by
  have hp : polygonProjection (fanPolygonPoint P q u) ∈ cuffComplement c := by
    rw [polygonProjection_eq P q u]
    exact h
  exact ((P.closedMap q.1).offCuff (fanPolygonPoint P q u) hp).trans
    (congrArg (fun y : cuffComplement c => (P.core.compression y).val)
      (Subtype.ext (polygonProjection_eq P q u)))

theorem faceMap_interior_projects_offCuff (P : MarkedPolygonFamily A D o) (q : FanFace P)
    (u : faceDomain P q) (h : closedFaceMap P q u ∈ interior (truncatedCore D)) :
    X.projection u.val ∈ cuffComplement c := by
  rcases closedMap_interior_or_signed (P.closedMap q.1) (P.center q.1).property.2
    (fanPolygonPoint P q u) with ⟨hproj, _⟩ | ⟨a, ha, he⟩
  · rwa [polygonProjection_eq P q u] at hproj
  · have hbound : closedFaceMap P q u ∈ boundary D a := by
      change (P.closedMap q.1).map (fanPolygonPoint P q u) ∈ boundary D a
      rw [he]
      rcases a with ⟨i, b⟩
      exact mem_range_self _
    have hf : closedFaceMap P q u ∈ frontier (truncatedCore D) := by
      rw [truncatedCore_frontier]
      exact mem_iUnion.mpr ⟨a, hbound⟩
    exact (hf.2 h).elim

/-- The closed descendants cover the original cut side after projection
and restriction to the cuff complement. -/
theorem side_eq_projected_descendants (P : MarkedPolygonFamily A D o)
    (k : Fin P.core.count) (n : ℕ) :
    side P.core k = cuffComplement c ∩ ⋃ s : RefinedFace P k n, X.projection '' s.2.val.region := by
  ext y
  change (∃ v : cuffComplement c, (P.core.compression v).val ∈ P.core.interior k ∧ v.val = y) ↔ _
  constructor
  · rintro ⟨v, hv, rfl⟩
    let p : P.core.piece k := ⟨(P.core.compression v).val, hv.1⟩
    have hp : p ∈ ⋃ s : RefinedFace P k n, range (refinedFaceMap s) := by
      rw [refinedFaces_cover_piece P k n]
      exact mem_univ _
    obtain ⟨s, u, hu⟩ := mem_iUnion.mp hp
    have he : closedFaceMap P s.1.val (parentPoint s u) = (P.core.compression v).val :=
      congrArg Subtype.val hu
    have hi : closedFaceMap P s.1.val (parentPoint s u) ∈ interior (truncatedCore D) := by
      rw [he]
      exact (P.core.compression v).property
    have hoff : X.projection u.val ∈ cuffComplement c :=
      faceMap_interior_projects_offCuff P s.1.val (parentPoint s u) hi
    have hcomp := (faceMap_offCuff P s.1.val (parentPoint s u) hoff).symm.trans he
    have hproj : X.projection u.val = v.val :=
      congrArg Subtype.val (P.core.compression.injective (Subtype.ext hcomp))
    exact ⟨v.property, mem_iUnion.mpr ⟨s, u.val, u.property, hproj⟩⟩
  · rintro ⟨hy, h⟩
    obtain ⟨s, u, hu, rfl⟩ := mem_iUnion.mp h
    let v : s.2.val.region := ⟨u, hu⟩
    have he : closedFaceMap P s.1.val (parentPoint s v) =
        (P.core.compression ⟨X.projection u, hy⟩).val :=
      faceMap_offCuff P s.1.val (parentPoint s v) hy
    have hp : (P.core.compression ⟨X.projection u, hy⟩).val ∈ P.core.piece k := by
      rw [← he]
      exact (refinedFaceMap s v).property
    exact ⟨⟨X.projection u, hy⟩, ⟨hp, (P.core.compression ⟨X.projection u, hy⟩).property⟩, rfl⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedProjection
