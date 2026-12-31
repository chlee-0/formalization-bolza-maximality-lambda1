/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffTopology
import Bolza.PaperSkeleton.BersDraft.CutMeshExistOpenPartition

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffCircle

open Set Topology Model Geodesics
open CutMeshPolygonMarks CutMeshExistCircleSubdivision CutMeshExistOpenPartition
open CutMeshExistRefinedCuffArcs CutMeshExistRefinedCuffDisjoint CutMeshExistRefinedCuffTopology
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {a : Fin 3 × Bool} {n : ℕ}

def refinedCuffMarks (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) : Set UnitAddCircle :=
  boundaryMap D a ⁻¹' refinedCuffVertices P a n

def refinedCuffArc (e : RefinedCuffEdge P a n) : Set UnitAddCircle :=
  boundaryMap D a ⁻¹' openCuffSubedge e

theorem refinedCuffMarks_finite (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :
    (refinedCuffMarks P a n).Finite :=
  (refinedCuffVertices_finite P a n).preimage (boundaryMap_closedEmbedding D a).injective.injOn

theorem refinedCuffMarks_nonempty (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :
    (refinedCuffMarks P a n).Nonempty := by
  obtain ⟨y, hy⟩ := refinedCuffVertices_nonempty P a n
  obtain ⟨θ, rfl⟩ := refinedCuffVertices_subset_boundary P a n hy
  exact ⟨θ, hy⟩

theorem refinedCuffArc_image (e : RefinedCuffEdge P a n) :
    boundaryMap D a '' refinedCuffArc e = openCuffSubedge e :=
  image_preimage_eq_of_subset ((openCuffSubedge_subset_base e).trans e.1.property)

theorem refinedCuffArc_closure_image (e : RefinedCuffEdge P a n) :
    boundaryMap D a '' closure (refinedCuffArc e) = closedCuffSubedge e := by
  rw [← (boundaryMap_closedEmbedding D a).closure_image_eq, refinedCuffArc_image,
    closure_openCuffSubedge]

theorem refinedCuffArc_nonempty (e : RefinedCuffEdge P a n) : (refinedCuffArc e).Nonempty := by
  obtain ⟨y, hy⟩ := openCuffSubedge_nonempty e
  obtain ⟨θ, rfl⟩ := e.1.property (openCuffSubedge_subset_base e hy)
  exact ⟨θ, hy⟩

private theorem refinedCuffArc_open (e : RefinedCuffEdge P a n) : IsOpen (refinedCuffArc e) := by
  let F (θ : UnitAddCircle) : boundary D a := ⟨boundaryMap D a θ, mem_range_self θ⟩
  have hF : Continuous F := (CutMeshExistBoundaryStrata.boundaryMap_continuous D a).subtype_mk _
  exact (openCuffSubedge_relatively_open e).preimage hF

private theorem refinedCuffArc_isPreconnected (e : RefinedCuffEdge P a n) :
    IsPreconnected (refinedCuffArc e) := by
  apply (boundaryMap_closedEmbedding D a).isEmbedding.isInducing.isPreconnected_image.mp
  rw [refinedCuffArc_image]
  exact openCuffSubedge_isPreconnected e

theorem iUnion_refinedCuffArc (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :
    (⋃ e : RefinedCuffEdge P a n, refinedCuffArc e) = (refinedCuffMarks P a n)ᶜ := by
  ext θ
  constructor
  · intro h hn
    obtain ⟨e, he⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (openCuffSubedge_disjoint_vertices e) he hn
  · intro h
    have hb : boundaryMap D a θ ∈ boundary D a := mem_range_self θ
    obtain ⟨e, he⟩ := mem_iUnion.mp ((closedCuffSubedges_cover P a n).symm.le hb)
    rcases (closedCuffSubedge_eq_union e).le he with ho | hv
    · exact mem_iUnion.mpr ⟨e, ho⟩
    · simp only [mem_insert_iff, mem_singleton_iff] at hv
      rcases hv with hv | hv
      · exact (h (Or.inl ⟨e, hv.symm⟩)).elim
      · exact (h (Or.inr ⟨e, hv.symm⟩)).elim

theorem refinedCuffArc_eq_component (e : RefinedCuffEdge P a n)
    {θ : UnitAddCircle} (hθ : θ ∈ refinedCuffArc e) :
    refinedCuffArc e = connectedComponentIn (refinedCuffMarks P a n)ᶜ θ := by
  refine part_eq_connectedComponentIn (fun e : RefinedCuffEdge P a n => refinedCuffArc e)
    refinedCuffArc_open refinedCuffArc_isPreconnected ?_ (iUnion_refinedCuffArc P a n) e hθ
  intro f g hfg
  apply Set.disjoint_left.mpr
  intro θ hf hg
  have hg' : boundaryMap D a θ ∈ openCuffSubedge g := hg
  exact Set.disjoint_left.mp (openCuffSubedge_disjoint_other_closed hfg) hf
    (image_subset_range (subedgeMap g) _ hg')

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffCircle
