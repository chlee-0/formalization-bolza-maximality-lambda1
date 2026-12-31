/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedFaceLabels
public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedSignedCycles

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffLabels

open Set Topology Model Geodesics
open CutMeshClosedFan CutMeshPolygonMarks CutMeshTriangleBoundary
open CutMeshExistBoundaryStrata CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels
open CutMeshExistRefinedCuffArcs CutMeshExistRefinedCuffDisjoint
open CutMeshExistRefinedCuffTopology CutMeshExistRefinedSignedCycles
open CutMeshExistNativeSpokeHalves
open CutMeshEqualityPantsNativeRefinementBoundary
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open ThinPartFanMeasure
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {a : Fin 3 × Bool} {n : ℕ}

private theorem range_subedgeMap_eq (e : RefinedCuffEdge P a n) :
    closedCuffSubedge e = closedFaceMap P e.1.val ''
      (Subtype.val ⁻¹' spoke (first e) (last e)) := by
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨subedgePoint e u, u.property, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨⟨u.val, hu⟩, rfl⟩

private theorem open_subedgeMap_eq (e : RefinedCuffEdge P a n) :
    openCuffSubedge e = closedFaceMap P e.1.val ''
      (Subtype.val ⁻¹' openSpoke (first e) (last e)) := by
  ext y
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨subedgePoint e u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    have hc := ((openSpoke_eq_sdiff (endpoints_ne e)).le hu).1
    exact ⟨⟨u.val, hc⟩, hu, rfl⟩

/-- The boundary subedge images and endpoints occur together on a single
refined face slot in the numbered component. -/
theorem cuffSubedge_occurs (e : RefinedCuffEdge P a n) :
    ∃ (s : RefinedFace P (P.core.incident a) n) (i : Fin 3),
      openCuffSubedge e = refinedOpenEdgeImage s i ∧
      closedCuffSubedge e = refinedClosedEdgeImage s i ∧
      cutEnds e = s(refinedCornerImage s i, refinedCornerImage s (i + 1)) := by
  obtain ⟨T, hT, he⟩ := cuffSubedge_is_descendant_edge e
  have he' : s(first e, last e) ∈ triangleEdges T := by
    rw [endpointPair e]
    exact he
  obtain ⟨i, hi⟩ := native_edge_exists_slot T he'
  let s : RefinedFace P (P.core.incident a) n :=
    ⟨⟨e.1.val, cuffBase_component P e.1⟩, ⟨T, hT⟩⟩
  let u := subedgePoint e (startPoint e)
  let v := subedgePoint e (endPoint e)
  have hu : u.val = first e := rfl
  have hv : v.val = last e := rfl
  refine ⟨s, i, ?_, ?_, ?_⟩
  · change openCuffSubedge e = closedFaceMap P e.1.val ''
      (Subtype.val ⁻¹' openSpoke (nativeCorner T i) (nativeCorner T (i + 1)))
    rw [open_subedgeMap_eq]
    rcases Sym2.eq_iff.mp hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, openSpoke_reverse (first e) (last e)]
  · change closedCuffSubedge e = closedFaceMap P e.1.val ''
      (Subtype.val ⁻¹' spoke (nativeCorner T i) (nativeCorner T (i + 1)))
    rw [range_subedgeMap_eq]
    rcases Sym2.eq_iff.mp hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [h₁, h₂]
    · rw [h₁, h₂, spoke_symm (first e) (last e)]
  · change s(closedFaceMap P e.1.val u, closedFaceMap P e.1.val v) =
      s(refinedCornerImage s i, refinedCornerImage s (i + 1))
    rcases Sym2.eq_iff.mp hi with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [refinedCornerImage_eq s i u (h₁.trans hu.symm),
        refinedCornerImage_eq s (i + 1) v (h₂.trans hv.symm)]
    · rw [refinedCornerImage_eq s i v (h₁.trans hv.symm),
        refinedCornerImage_eq s (i + 1) u (h₂.trans hu.symm), Sym2.eq_swap]

theorem cuffVertices_subset_refinedLabels (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool)
    (n : ℕ) : refinedCuffVertices P a n ⊆ refinedVertexLabels P (P.core.incident a) n := by
  rintro y (⟨e, rfl⟩ | ⟨e, rfl⟩)
  · obtain ⟨s, i, _, _, h⟩ := cuffSubedge_occurs e
    rcases Sym2.eq_iff.mp h with ⟨h₁, _⟩ | ⟨h₁, _⟩
    · exact ⟨(s, i), h₁.symm⟩
    · exact ⟨(s, i + 1), h₁.symm⟩
  · obtain ⟨s, i, _, _, h⟩ := cuffSubedge_occurs e
    rcases Sym2.eq_iff.mp h with ⟨_, h₂⟩ | ⟨_, h₂⟩
    · exact ⟨(s, i + 1), h₂.symm⟩
    · exact ⟨(s, i), h₂.symm⟩

theorem cuffEdge_mem_refinedLabels (e : RefinedCuffEdge P a n) :
    openCuffSubedge e ∈ refinedEdgeLabels P (P.core.incident a) n := by
  obtain ⟨s, i, ho, _, _⟩ := cuffSubedge_occurs e
  exact ⟨(s, i), ho.symm⟩

theorem openCuffSubedge_injective (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :
    Function.Injective (fun e : RefinedCuffEdge P a n => openCuffSubedge e) := by
  intro e f he
  by_contra hne
  obtain ⟨z, hz⟩ := openCuffSubedge_nonempty e
  exact Set.disjoint_left.mp (openCuffSubedge_disjoint_other_closed hne) hz
    (image_subset_range (subedgeMap f) _ (he.le hz))

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffLabels
