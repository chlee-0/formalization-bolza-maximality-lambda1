/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsCutSlotCount
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsRefinedSlotParameter
import Bolza.PaperSkeleton.BersDraft.CutMeshExistPieceLabels
import Mathlib.Tactic.FinCases

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedCuffIncidence

open Set Model Geodesics Convexity
open CutMeshClosedFan CutMeshPolygonMarks CutMeshExistPieceLabels
open CutMeshExistRefinedFaces CutMeshExistRefinedCharacteristic CutMeshExistRefinedFaceLabels
open CutMeshExistRefinedCuffArcs CutMeshExistRefinedCuffDisjoint
open CutMeshExistRefinedCuffLabels CutMeshExistRefinedCuffTopology CutMeshExistNumberedCuffCycles
open CutMeshEqualityPantsCutSlotCount CutMeshEqualityPantsNativeHeight
open CutMeshEqualityPantsNativeRefinement
open CutMeshEqualityPantsRefinedCutIncidence CutMeshEqualityPantsRefinedCWCells
open CutMeshEqualityPantsRefinedSimplexSides CutMeshEqualityPantsRefinedSlotParameter
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n : ℕ}

private theorem corner_mem_vertexSet (T : NativeTriangle) (i : Fin 3) :
    nativeCorner T i ∈ vertexSet T := by
  fin_cases i
  · exact mem_insert _ _
  · exact mem_insert_of_mem _ (mem_insert _ _)
  · exact mem_insert_of_mem _ (mem_insert_of_mem _ (mem_singleton _))

private theorem refined_vertex_not_on_open_edge {l : Fin P.core.count}
    (S : RefinedFace P k n) (i : Fin 3) (U : RefinedFace P l n) (j : Fin 3) :
    refinedCornerImage S i ∉ refinedOpenEdgeImage U j := by
  let w := parentPoint S (refinedSimplexChart S (StdSimplex.single i))
  have hw : w.val ∈ vertexSet S.2.val := by
    change (refinedSimplexChart S (StdSimplex.single i)).val ∈ vertexSet S.2.val
    rw [refinedSimplexChart_corner]
    exact corner_mem_vertexSet S.2.val i
  exact cut_vertex_not_mem_refined_open_edge P n U.2.property S.2.property
    (cyclicSlot_mem U.2.val j) w hw

private theorem cuff_point_vertex_or_open_subedge (P : MarkedPolygonFamily A D x)
    (a : Fin 3 × Bool) (n : ℕ) {y : X.carrier} (hy : y ∈ boundary D a) :
    y ∈ refinedCuffVertices P a n ∨ ∃ e : RefinedCuffEdge P a n, y ∈ openCuffSubedge e := by
  obtain ⟨e, he⟩ := mem_iUnion.mp ((closedCuffSubedges_cover P a n).symm.le hy)
  rcases (closedCuffSubedge_eq_union e).le he with ho | hv
  · exact Or.inr ⟨e, ho⟩
  · left
    rcases mem_insert_iff.mp hv with h | h
    · exact Or.inl ⟨e, h.symm⟩
    · exact Or.inr ⟨e, (mem_singleton_iff.mp h).symm⟩

theorem refined_vertex_on_signed_cuff_iff (v : refinedVertexLabels P k n)
    (a : Fin 3 × Bool) : v.val ∈ boundary D a ↔ v.val ∈ refinedCuffVertices P a n := by
  refine ⟨fun hb => ?_, fun hv => refinedCuffVertices_subset_boundary P a n hv⟩
  rcases cuff_point_vertex_or_open_subedge P a n hb with hv | ⟨e, he⟩
  · exact hv
  · obtain ⟨⟨S, i⟩, hS⟩ := v.property
    obtain ⟨U, j, h, _, _⟩ := cuffSubedge_occurs e
    change refinedCornerImage S i = v.val at hS
    have hm : refinedCornerImage S i ∈ refinedOpenEdgeImage U j := by
      rw [hS]
      exact h.le he
    exact (refined_vertex_not_on_open_edge S i U j hm).elim

theorem refined_edge_on_signed_cuff_iff (e : refinedEdgeLabels P k n)
    (a : Fin 3 × Bool) {y : X.carrier} (hy : y ∈ e.val) :
    y ∈ boundary D a ↔ ∃ f : RefinedCuffEdge P a n, openCuffSubedge f = e.val := by
  refine ⟨fun hb => ?_, ?_⟩
  · let p := refinedSlotRepresentative e
    have hp : refinedOpenEdgeImage p.1 p.2 = e.val := refinedSlotRepresentative_trace e
    rcases cuff_point_vertex_or_open_subedge P a n hb with hv | ⟨f, hf⟩
    · obtain ⟨⟨S, i⟩, hh⟩ := cuffVertices_subset_refinedLabels P a n hv
      change refinedCornerImage S i = y at hh
      have hm : refinedCornerImage S i ∈ refinedOpenEdgeImage p.1 p.2 := by
        rw [hh]
        exact hp.symm.le hy
      exact (refined_vertex_not_on_open_edge S i p.1 p.2 hm).elim
    · obtain ⟨S, i, h, _, _⟩ := cuffSubedge_occurs f
      have he : refinedOpenEdgeImage S i = refinedOpenEdgeImage p.1 p.2 :=
        refined_open_edge_images_eq_of_contact P n S.2.property p.1.2.property
          (cyclicSlot_mem S.2.val i) (cyclicSlot_mem p.1.2.val p.2) ⟨y, h.le hf, hp.symm.le hy⟩
      exact ⟨f, h.trans (he.trans hp)⟩
  · rintro ⟨f, hf⟩
    exact f.1.property (openCuffSubedge_subset_base f (hf.symm.le hy))

private theorem signed_cuff_incident_of_piece_point {y : X.carrier} (hy : y ∈ P.core.piece k)
    {a : Fin 3 × Bool} (ha : y ∈ boundary D a) : P.core.incident a = k := by
  by_contra h
  exact Set.disjoint_left.mp (P.core.piece_disjoint h) (P.core.boundary_subset_piece a ha) hy

theorem numbered_vertex_boundary_iff {v : ℕ} (ν : refinedVertexLabels P k n ≃ Fin v) (j : Fin v) :
    (∃ a : Fin 3 × Bool, (ν.symm j).val ∈ boundary D a) ↔
      ∃ a : IncidentCuff P k, j ∈ range (numberedCuffVertex ν a) := by
  constructor
  · rintro ⟨a, ha⟩
    let b : IncidentCuff P k :=
      ⟨a, signed_cuff_incident_of_piece_point (refinedCellVertexPoint (ν.symm j)).property ha⟩
    let u : refinedCuffVertices P a n :=
      ⟨(ν.symm j).val, (refined_vertex_on_signed_cuff_iff (ν.symm j) a).mp ha⟩
    refine ⟨b, u, ν.symm.injective (Subtype.ext ?_)⟩
    exact numberedCuffVertex_point ν b u
  · rintro ⟨a, u, rfl⟩
    refine ⟨a.val, ?_⟩
    rw [numberedCuffVertex_point]
    exact refinedCuffVertices_subset_boundary P a.val n u.property

theorem numbered_edge_boundary_iff {m : ℕ} (η : refinedEdgeLabels P k n ≃ Fin m)
    (j : Fin m) {y : X.carrier} (hy : y ∈ (η.symm j).val) :
    (∃ a : Fin 3 × Bool, y ∈ boundary D a) ↔
      ∃ a : IncidentCuff P k, j ∈ range (numberedCuffEdge η a) := by
  constructor
  · rintro ⟨a, ha⟩
    let p := refinedSlotRepresentative (η.symm j)
    have hp : refinedOpenEdgeImage p.1 p.2 = (η.symm j).val := refinedSlotRepresentative_trace (η.symm j)
    obtain ⟨u, _, hu⟩ := hp.symm.le hy
    have hpiece : y ∈ P.core.piece k := hu ▸ closedFaceMap_mem_piece P p.1.1 u
    let b : IncidentCuff P k := ⟨a, signed_cuff_incident_of_piece_point hpiece ha⟩
    obtain ⟨f, hf⟩ := (refined_edge_on_signed_cuff_iff (η.symm j) a hy).mp ha
    refine ⟨b, f, η.symm.injective (Subtype.ext ?_)⟩
    exact (numberedCuffEdge_image η b f).trans hf
  · rintro ⟨a, f, hj⟩
    refine ⟨a.val, ?_⟩
    have he : (η.symm j).val = openCuffSubedge f := by
      rw [← hj, numberedCuffEdge_image]
    exact f.1.property (openCuffSubedge_subset_base f (he.le hy))

open scoped Classical in
/-- The finite side fibre has cardinal one precisely on the numbered
signed cuff edge ranges, and cardinal two otherwise. -/
theorem numbered_refined_edge_slot_card_of_cuffs {m : ℕ}
    (η : refinedEdgeLabels P k n ≃ Fin m) (a : Fin m) :
    Nat.card {p : RefinedFace P k n × Fin 3 // numberedRefinedSide η p.1 p.2 = a} =
      if ∃ b : IncidentCuff P k, a ∈ range (numberedCuffEdge η b) then 1 else 2 := by
  let p := refinedSlotRepresentative (η.symm a)
  obtain ⟨y, hy⟩ := refined_open_edge_nonempty p.1 p.2
  have hy' : y ∈ (η.symm a).val := (refinedSlotRepresentative_trace (η.symm a)).le hy
  simpa only [numbered_edge_boundary_iff η a hy'] using numbered_refined_edge_slot_card η a hy'

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedCuffIncidence
