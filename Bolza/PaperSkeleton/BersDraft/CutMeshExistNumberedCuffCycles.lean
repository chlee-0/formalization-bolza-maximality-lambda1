/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffLabels
import Mathlib.SetTheory.Cardinal.NatCard

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedCuffCycles

open Set Model Geodesics
open CutMeshBase CutMeshPolygonMarks CutMeshExistRefinedFaces
open CutMeshExistRefinedFaceLabels CutMeshExistRefinedCuffLabels
open CutMeshExistRefinedCuffArcs CutMeshExistRefinedCuffDisjoint
open CutMeshExistRefinedCuffTopology CutMeshExistRefinedSignedCycles
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyCutCore CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {k : Fin P.core.count} {n v e : ℕ}

abbrev IncidentCuff (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) :=
  {a : Fin 3 × Bool // P.core.incident a = k}

def cuffLabel (P : MarkedPolygonFamily A D o) (k : Fin P.core.count) :
    Fin (P.core.boundaryCount k) ≃ IncidentCuff P k :=
  (Finite.equivFin (IncidentCuff P k)).symm

/-- A cuff vertex is the same point label as its occurrence on a descendant face. -/
def numberedCuffVertex (ν : refinedVertexLabels P k n ≃ Fin v) (a : IncidentCuff P k) :
    refinedCuffVertices P a.val n ↪ Fin v where
  toFun u := ν ⟨u.val, (congrArg (fun k' => refinedVertexLabels P k' n) a.property).le
    (cuffVertices_subset_refinedLabels P a.val n u.property)⟩
  inj' := fun _ _ h =>
    Subtype.ext (congrArg (fun z : refinedVertexLabels P k n => z.val) (ν.injective h))

/-- Edge labels use the open image, as in the refined incidence proof. -/
def numberedCuffEdge (η : refinedEdgeLabels P k n ≃ Fin e) (a : IncidentCuff P k) :
    RefinedCuffEdge P a.val n ↪ Fin e where
  toFun j := η ⟨openCuffSubedge j, (congrArg (fun k' => refinedEdgeLabels P k' n) a.property).le
    (cuffEdge_mem_refinedLabels j)⟩
  inj' := fun _ _ h => openCuffSubedge_injective P a.val n
    (congrArg (fun z : refinedEdgeLabels P k n => z.val) (η.injective h))

theorem numberedCuffVertex_point (ν : refinedVertexLabels P k n ≃ Fin v) (a : IncidentCuff P k)
    (u : refinedCuffVertices P a.val n) : (ν.symm (numberedCuffVertex ν a u)).val = u.val := by
  change (ν.symm (ν _)).val = _
  rw [ν.symm_apply_apply]

theorem numberedCuffEdge_image (η : refinedEdgeLabels P k n ≃ Fin e) (a : IncidentCuff P k)
    (j : RefinedCuffEdge P a.val n) : (η.symm (numberedCuffEdge η a j)).val = openCuffSubedge j := by
  change (η.symm (η _)).val = _
  rw [η.symm_apply_apply]

theorem numberedCuffVertices_disjoint (ν : refinedVertexLabels P k n ≃ Fin v) :
    Pairwise (fun a b : IncidentCuff P k =>
      Disjoint (range (numberedCuffVertex ν a)) (range (numberedCuffVertex ν b))) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, rfl⟩ ⟨w, hw⟩
  have h : (ν.symm (numberedCuffVertex ν b w)).val = (ν.symm (numberedCuffVertex ν a u)).val :=
    congrArg (fun i : Fin v => (ν.symm i).val) hw
  rw [numberedCuffVertex_point, numberedCuffVertex_point] at h
  exact Set.disjoint_left.mp (refinedCuffVertices_disjoint P n (fun he => hab (Subtype.ext he)))
    u.property (h ▸ w.property)

theorem numberedCuffEdges_disjoint (η : refinedEdgeLabels P k n ≃ Fin e) :
    Pairwise (fun a b : IncidentCuff P k =>
      Disjoint (range (numberedCuffEdge η a)) (range (numberedCuffEdge η b))) := by
  intro a b hab
  apply Set.disjoint_left.mpr
  rintro _ ⟨u, rfl⟩ ⟨w, hw⟩
  have h : (η.symm (numberedCuffEdge η b w)).val = (η.symm (numberedCuffEdge η a u)).val :=
    congrArg (fun i : Fin e => (η.symm i).val) hw
  rw [numberedCuffEdge_image, numberedCuffEdge_image] at h
  obtain ⟨z, hz⟩ := openCuffSubedge_nonempty u
  exact Set.disjoint_left.mp (boundary_pairwise_disjoint D (fun he => hab (Subtype.ext he)))
    (u.1.property (openCuffSubedge_subset_base u hz))
    (w.1.property (openCuffSubedge_subset_base w (h.symm.le hz)))

def numberedRefinedCorner (ν : refinedVertexLabels P k n ≃ Fin v) (s : RefinedFace P k n)
    (i : Fin 3) : Fin v :=
  ν ⟨refinedCornerImage s i, mem_range_self (s, i)⟩

def numberedRefinedSide (η : refinedEdgeLabels P k n ≃ Fin e) (s : RefinedFace P k n)
    (i : Fin 3) : Fin e :=
  η ⟨refinedOpenEdgeImage s i, mem_range_self (s, i)⟩

theorem numberedRefinedCorner_point (ν : refinedVertexLabels P k n ≃ Fin v)
    (s : RefinedFace P k n) (i : Fin 3) :
    (ν.symm (numberedRefinedCorner ν s i)).val = refinedCornerImage s i := by
  change (ν.symm (ν _)).val = _
  rw [ν.symm_apply_apply]

private theorem cuffSubedge_occurs_on_numberedSide (η : refinedEdgeLabels P k n ≃ Fin e)
    (a : IncidentCuff P k) (j : RefinedCuffEdge P a.val n) :
    ∃ (s : RefinedFace P k n) (i : Fin 3), numberedCuffEdge η a j = numberedRefinedSide η s i ∧
      closedCuffSubedge j = refinedClosedEdgeImage s i ∧
      cutEnds j = s(refinedCornerImage s i, refinedCornerImage s (i + 1)) := by
  let Occurs (k' : Fin P.core.count) : Prop := ∃ (s : RefinedFace P k' n) (i : Fin 3),
      openCuffSubedge j = refinedOpenEdgeImage s i ∧
      closedCuffSubedge j = refinedClosedEdgeImage s i ∧
      cutEnds j = s(refinedCornerImage s i, refinedCornerImage s (i + 1))
  have ho : Occurs k := (congrArg Occurs a.property).mp (cuffSubedge_occurs j)
  obtain ⟨s, i, hop, hclosed, hends⟩ := ho
  exact ⟨s, i, congrArg η (Subtype.ext hop), hclosed, hends⟩

/-- The face joins of the numbered mesh give the endpoint pairs
of its signed cuff edges. -/
theorem numberedCuffEdge_ends (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (ends : Fin e → Sym2 (Fin v))
    (hjoin : ∀ (s : RefinedFace P k n) (i : Fin 3), ends (numberedRefinedSide η s i) =
      s(numberedRefinedCorner ν s i, numberedRefinedCorner ν s (i + 1)))
    (a : IncidentCuff P k) (j : RefinedCuffEdge P a.val n) :
    Sym2.map (fun i : Fin v => (ν.symm i).val) (ends (numberedCuffEdge η a j)) = cutEnds j := by
  obtain ⟨s, i, he, _, hends⟩ := cuffSubedge_occurs_on_numberedSide η a j
  rw [he, hjoin, Sym2.map_mk, numberedRefinedCorner_point, numberedRefinedCorner_point, hends]

/-- The closed range formula for the numbered face slots restricts to
the same formula on the numbered cuff edges. -/
theorem numberedCuffEdge_trace (η : refinedEdgeLabels P k n ≃ Fin e) (trace : Fin e → Set X.carrier)
    (htrace : ∀ (s : RefinedFace P k n) (i : Fin 3), trace (numberedRefinedSide η s i) =
      refinedClosedEdgeImage s i)
    (a : IncidentCuff P k) (j : RefinedCuffEdge P a.val n) :
    trace (numberedCuffEdge η a j) = closedCuffSubedge j := by
  obtain ⟨s, i, he, hclosed, _⟩ := cuffSubedge_occurs_on_numberedSide η a j
  rw [he, htrace, hclosed]

/-- The checked geometric order gives the cycle on any numbering of
the actual vertex and open edge labels, with the same edge endpoint map. -/
def numberCycle (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (a : IncidentCuff P k) (ends : Fin e → Sym2 (Fin v))
    (he : ∀ j : RefinedCuffEdge P a.val n,
      Sym2.map (fun i : Fin v => (ν.symm i).val) (ends (numberedCuffEdge η a j)) = cutEnds j)
    (C : RefinedSignedBoundaryCycle P a.val n) : BoundaryCycle ends where
  length := C.length
  vertex := numberedCuffVertex ν a ∘ C.vertex
  edge := numberedCuffEdge η a ∘ C.edge
  vertex_injective := (numberedCuffVertex ν a).injective.comp C.vertex.injective
  edge_injective := (numberedCuffEdge η a).injective.comp C.edge.injective
  along i := by
    apply Sym2.map.injective (f := fun j : Fin v => (ν.symm j).val)
      (fun _ _ h => ν.symm.injective (Subtype.ext h))
    change Sym2.map _ (ends (numberedCuffEdge η a (C.edge i.castSucc))) = Sym2.map _
      s(numberedCuffVertex ν a (C.vertex i.castSucc), numberedCuffVertex ν a (C.vertex i.succ))
    rw [he, Sym2.map_mk, numberedCuffVertex_point, numberedCuffVertex_point, C.along]
  close := by
    apply Sym2.map.injective (f := fun j : Fin v => (ν.symm j).val)
      (fun _ _ h => ν.symm.injective (Subtype.ext h))
    change Sym2.map _ (ends (numberedCuffEdge η a (C.edge (Fin.last C.length)))) = Sym2.map _
      s(numberedCuffVertex ν a (C.vertex (Fin.last C.length)), numberedCuffVertex ν a (C.vertex 0))
    rw [he, Sym2.map_mk, numberedCuffVertex_point, numberedCuffVertex_point, C.close]

theorem numberCycle_vertex_range (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (a : IncidentCuff P k) (ends : Fin e → Sym2 (Fin v))
    (he : ∀ j : RefinedCuffEdge P a.val n,
      Sym2.map (fun i : Fin v => (ν.symm i).val) (ends (numberedCuffEdge η a j)) = cutEnds j)
    (C : RefinedSignedBoundaryCycle P a.val n) :
    range (numberCycle ν η a ends he C).vertex = range (numberedCuffVertex ν a) := by
  change range (numberedCuffVertex ν a ∘ C.vertex) = _
  rw [range_comp, C.vertex.surjective.range_eq, image_univ]

theorem numberCycle_edge_range (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (a : IncidentCuff P k) (ends : Fin e → Sym2 (Fin v))
    (he : ∀ j : RefinedCuffEdge P a.val n,
      Sym2.map (fun i : Fin v => (ν.symm i).val) (ends (numberedCuffEdge η a j)) = cutEnds j)
    (C : RefinedSignedBoundaryCycle P a.val n) :
    range (numberCycle ν η a ends he C).edge = range (numberedCuffEdge η a) := by
  change range (numberedCuffEdge η a ∘ C.edge) = _
  rw [range_comp, C.edge.surjective.range_eq, image_univ]

theorem numberCycle_trace (ν : refinedVertexLabels P k n ≃ Fin v)
    (η : refinedEdgeLabels P k n ≃ Fin e) (a : IncidentCuff P k) (ends : Fin e → Sym2 (Fin v))
    (he : ∀ j : RefinedCuffEdge P a.val n,
      Sym2.map (fun i : Fin v => (ν.symm i).val) (ends (numberedCuffEdge η a j)) = cutEnds j)
    (C : RefinedSignedBoundaryCycle P a.val n) (trace : Fin e → Set X.carrier)
    (ht : ∀ j, trace (numberedCuffEdge η a j) = closedCuffSubedge j) :
    (⋃ i, trace ((numberCycle ν η a ends he C).edge i)) = boundary D a.val := by
  change (⋃ i, trace (numberedCuffEdge η a (C.edge i))) = boundary D a.val
  simp_rw [ht]
  exact C.trace

end Bolza.PaperSkeleton.BersDraft.CutMeshExistNumberedCuffCycles
