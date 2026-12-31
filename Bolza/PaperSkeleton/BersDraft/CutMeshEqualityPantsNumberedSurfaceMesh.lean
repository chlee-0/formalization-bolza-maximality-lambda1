/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedConnectivity
public import Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedCuffIncidence
public import Bolza.PaperSkeleton.BersDraft.CutMeshIncidenceCounts
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedSurfaceMesh

open Set Model Geodesics
open CutMeshBase CutMeshIncidenceCounts CutMeshPolygonMarks CutMeshExistRefinedFaces CutMeshExistRefinedFaceLabels
open CutMeshExistRefinedSignedCycles CutMeshExistNumberedCuffCycles
open CutMeshEqualityPantsNumberedCellMaps CutMeshEqualityPantsNumberedConnectivity
open CutMeshEqualityPantsNumberedCuffIncidence
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}
variable {P : MarkedPolygonFamily A D x} {k : Fin P.core.count} {n v e f : ℕ}

def numberedRefinedCycle (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (b : Fin (P.core.boundaryCount k)) :
    BoundaryCycle (numberedRefinedEnds ν η) :=
  let a := cuffLabel P k b
  numberCycle ν η a (numberedRefinedEnds ν η)
    (numberedCuffEdge_ends ν η (numberedRefinedEnds ν η) (numberedRefined_faceJoins ν η) a)
    (Classical.choice (exists_refinedSignedBoundaryCycle P a.val n))

theorem numberedRefinedCycle_vertex_range (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (b : Fin (P.core.boundaryCount k)) :
    range (numberedRefinedCycle ν η b).vertex = range (numberedCuffVertex ν (cuffLabel P k b)) := by
  let a := cuffLabel P k b
  exact numberCycle_vertex_range ν η a (numberedRefinedEnds ν η)
    (numberedCuffEdge_ends ν η _ (numberedRefined_faceJoins ν η) a)
    (Classical.choice (exists_refinedSignedBoundaryCycle P a.val n))

theorem numberedRefinedCycle_edge_range (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (b : Fin (P.core.boundaryCount k)) :
    range (numberedRefinedCycle ν η b).edge = range (numberedCuffEdge η (cuffLabel P k b)) := by
  let a := cuffLabel P k b
  exact numberCycle_edge_range ν η a (numberedRefinedEnds ν η)
    (numberedCuffEdge_ends ν η _ (numberedRefined_faceJoins ν η) a)
    (Classical.choice (exists_refinedSignedBoundaryCycle P a.val n))

def numberedRefinedBoundaryEdges (η : refinedEdgeLabels P k n ≃ Fin e) : Finset (Fin e) := by
  classical
  exact Finset.univ.filter (fun a => ∃ b : IncidentCuff P k, a ∈ range (numberedCuffEdge η b))

theorem mem_numberedRefinedBoundaryEdges (η : refinedEdgeLabels P k n ≃ Fin e) (a : Fin e) :
    a ∈ numberedRefinedBoundaryEdges η ↔ ∃ b : IncidentCuff P k, a ∈ range (numberedCuffEdge η b) := by
  classical
  simp [numberedRefinedBoundaryEdges]

open scoped Classical in
theorem numberedRefined_edgeSlots_card (φ : RefinedFace P k n ≃ Fin f)
    (η : refinedEdgeLabels P k n ≃ Fin e) (a : Fin e) :
    (edgeSlots (fun q => numberedRefinedSide η (φ.symm q)) a).card =
      if a ∈ numberedRefinedBoundaryEdges η then 1 else 2 := by
  let S := edgeSlots (fun q => numberedRefinedSide η (φ.symm q)) a
  let E : S ≃ {p : RefinedFace P k n × Fin 3 // numberedRefinedSide η p.1 p.2 = a} :=
    { toFun := fun p => ⟨(φ.symm p.val.1, p.val.2), (mem_edgeSlots _ _ _).mp p.property⟩
      invFun := fun p => ⟨(φ p.val.1, p.val.2), (mem_edgeSlots _ _ _).mpr
        (by simpa only [Equiv.symm_apply_apply] using p.property)⟩
      left_inv := fun p => Subtype.ext (Prod.ext (φ.apply_symm_apply p.val.1) rfl)
      right_inv := fun p => Subtype.ext (Prod.ext (φ.symm_apply_apply p.val.1) rfl) }
  have h := numbered_refined_edge_slot_card_of_cuffs η a
  rw [← Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  simpa only [mem_numberedRefinedBoundaryEdges] using h

/-- The numbered mesh on the actual compact cut uses all descendant side
occurrences and the checked signed cycle of each incident cuff. -/
def numberedRefinedSurfaceMesh (φ : RefinedFace P k n ≃ Fin f)
    (ν : refinedVertexLabels P k n ≃ Fin v) (η : refinedEdgeLabels P k n ≃ Fin e) :
    SurfaceMesh v e f (P.core.boundaryCount k) where
  ends := numberedRefinedEnds ν η
  corner q := numberedRefinedCorner ν (φ.symm q)
  faceEdge q := numberedRefinedSide η (φ.symm q)
  faceJoins q := numberedRefined_faceJoins ν η (φ.symm q)
  boundaryEdges := numberedRefinedBoundaryEdges η
  slotCount := numberedRefined_edgeSlots_card φ η
  cycle := numberedRefinedCycle ν η
  cycleVertices b d h := by
    change Disjoint (range (numberedRefinedCycle ν η b).vertex) (range (numberedRefinedCycle ν η d).vertex)
    rw [numberedRefinedCycle_vertex_range ν η b, numberedRefinedCycle_vertex_range ν η d]
    exact numberedCuffVertices_disjoint ν ((cuffLabel P k).injective.ne h)
  cycleEdges b d h := by
    change Disjoint (range (numberedRefinedCycle ν η b).edge) (range (numberedRefinedCycle ν η d).edge)
    rw [numberedRefinedCycle_edge_range ν η b, numberedRefinedCycle_edge_range ν η d]
    exact numberedCuffEdges_disjoint η ((cuffLabel P k).injective.ne h)
  boundaryCover a := by
    change a ∈ numberedRefinedBoundaryEdges η ↔ ∃ b, a ∈ range (numberedRefinedCycle ν η b).edge
    rw [mem_numberedRefinedBoundaryEdges]
    simp_rw [numberedRefinedCycle_edge_range]
    constructor
    · rintro ⟨b, hb⟩
      refine ⟨(cuffLabel P k).symm b, ?_⟩
      exact (congrArg (fun d : IncidentCuff P k => a ∈ range (numberedCuffEdge η d))
        ((cuffLabel P k).apply_symm_apply b)).mpr hb
    · rintro ⟨b, hb⟩
      exact ⟨cuffLabel P k b, hb⟩
  primalConnected := numberedRefined_primal_connected φ ν η
  dualConnected := numberedRefined_dual_connected φ η

/-- The vertex labels tested by the mesh angle sum are exactly the
vertices on the signed cuff circles of the compact cut. -/
theorem numberedRefined_boundaryVertices_iff (φ : RefinedFace P k n ≃ Fin f)
    (ν : refinedVertexLabels P k n ≃ Fin v) (η : refinedEdgeLabels P k n ≃ Fin e) (a : Fin v) :
    a ∈ boundaryVertices (numberedRefinedSurfaceMesh φ ν η) ↔
      ∃ b : Fin 3 × Bool, (ν.symm a).val ∈ boundary D b := by
  classical
  rw [numbered_vertex_boundary_iff ν]
  let M := numberedRefinedSurfaceMesh φ ν η
  change a ∈ Finset.univ.image (fun p : BoundaryIndex M => (M.cycle p.1).vertex p.2) ↔ _
  constructor
  · intro ha
    obtain ⟨⟨b, i⟩, _, hi⟩ := Finset.mem_image.mp ha
    exact ⟨cuffLabel P k b, (numberedRefinedCycle_vertex_range ν η b).le ⟨i, hi⟩⟩
  · rintro ⟨b, hb⟩
    let j := (cuffLabel P k).symm b
    have h : a ∈ range (numberedCuffVertex ν (cuffLabel P k j)) :=
      (congrArg (fun d : IncidentCuff P k => a ∈ range (numberedCuffVertex ν d))
        ((cuffLabel P k).apply_symm_apply b)).mpr hb
    obtain ⟨i, hi⟩ := (numberedRefinedCycle_vertex_range ν η j).symm.le h
    let p : BoundaryIndex M := ⟨j, i⟩
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hi⟩

end Bolza.PaperSkeleton.BersDraft.CutMeshEqualityPantsNumberedSurfaceMesh
