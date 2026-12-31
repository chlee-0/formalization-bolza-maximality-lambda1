/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistBoundaryArcTopology
public import Mathlib.Topology.Instances.AddCircle.Real
import Bolza.PaperSkeleton.BersDraft.CutMeshExistOpenPartition
import Mathlib.Topology.Constructions.SumProd

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistCircleSubdivision

open Set Topology Model Geodesics
open CutMeshExistBoundaryArcTopology CutMeshExistBoundaryStrata CutMeshExistSlotClosure
open CutMeshPolygonMarks CutMeshRadialSlotImages
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {x : ℍ}

def cuffMarks (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) : Set UnitAddCircle :=
  boundaryMap D a ⁻¹' cuffVertices P a

def cuffArc (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool)
    (q : CuffBase P a) : Set UnitAddCircle :=
  boundaryMap D a ⁻¹' openSlotImage P q.val 1

theorem boundaryMap_closedEmbedding (D : CuffCollars c) (a : Fin 3 × Bool) :
    IsClosedEmbedding (boundaryMap D a) :=
  ⟨(ambientChart_openEmbedding D a.1).isEmbedding.comp (isEmbedding_prodMkRight (signedRadius a.2)),
    signed_boundary_closed D a⟩

theorem cuffMarks_finite (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :
    (cuffMarks P a).Finite :=
  (cuffVertices_finite P a).preimage (boundaryMap_closedEmbedding D a).injective.injOn

theorem cuffMarks_nonempty (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :
    (cuffMarks P a).Nonempty := by
  obtain ⟨y, hy⟩ := cuffVertices_nonempty P a
  obtain ⟨θ, rfl⟩ := hy.2
  exact ⟨θ, hy⟩

theorem cuffArc_image (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) (q : CuffBase P a) :
    boundaryMap D a '' cuffArc P a q = openSlotImage P q.val 1 :=
  image_preimage_eq_of_subset q.property

theorem cuffArc_closure_image (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) (q : CuffBase P a) :
    boundaryMap D a '' closure (cuffArc P a q) = closedSlotImage P q.val 1 := by
  rw [← (boundaryMap_closedEmbedding D a).closure_image_eq,
    cuffArc_image P a q, closure_openSlotImage]

theorem cuffArc_nonempty (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) (q : CuffBase P a) :
    (cuffArc P a q).Nonempty := by
  obtain ⟨y, hy⟩ := openSlotImage_nonempty P q.val 1
  obtain ⟨θ, rfl⟩ := q.property hy
  exact ⟨θ, hy⟩

theorem cuffArc_open (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) (q : CuffBase P a) :
    IsOpen (cuffArc P a q) := by
  let F (θ : UnitAddCircle) : boundary D a := ⟨boundaryMap D a θ, mem_range_self θ⟩
  have hF : Continuous F := (boundaryMap_continuous D a).subtype_mk _
  exact (cuffBase_relatively_open P a q).preimage hF

theorem cuffArc_isPreconnected (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) (q : CuffBase P a) :
    IsPreconnected (cuffArc P a q) := by
  apply (boundaryMap_closedEmbedding D a).isEmbedding.isInducing.isPreconnected_image.mp
  rw [cuffArc_image P a q]
  exact openBaseImage_isPreconnected P q.val

theorem cuffArcs_pairwise_disjoint (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :
    Pairwise (fun q r : CuffBase P a => Disjoint (cuffArc P a q) (cuffArc P a r)) := by
  intro q r h
  exact Set.disjoint_left.mpr fun _ hq hr =>
    Set.disjoint_left.mp (cuffBase_openImages_disjoint P a h) hq hr

theorem iUnion_cuffArc (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) :
    (⋃ q : CuffBase P a, cuffArc P a q) = (cuffMarks P a)ᶜ := by
  ext θ
  constructor
  · intro h hn
    obtain ⟨q, hq⟩ := mem_iUnion.mp h
    exact Set.disjoint_left.mp (openSlot_disjoint_cutVertices P q.val 1) hq hn.1
  · intro h
    have hb : boundaryMap D a θ ∈ boundary D a := mem_range_self θ
    rw [boundary_eq_vertices_union_bases P a] at hb
    rcases hb with hm | he
    · exact (h hm).elim
    · obtain ⟨q, hq⟩ := mem_iUnion.mp he
      exact mem_iUnion.mpr ⟨q, hq⟩

/-- Each actual boundary edge is one connected component of its
signed cuff with precisely the mesh vertices removed. -/
theorem cuffArc_eq_component (P : MarkedPolygonFamily A D x) (a : Fin 3 × Bool) (q : CuffBase P a)
    {θ : UnitAddCircle} (hθ : θ ∈ cuffArc P a q) :
    cuffArc P a q = connectedComponentIn (cuffMarks P a)ᶜ θ :=
  CutMeshExistOpenPartition.part_eq_connectedComponentIn (cuffArc P a)
    (cuffArc_open P a) (cuffArc_isPreconnected P a) (cuffArcs_pairwise_disjoint P a)
    (iUnion_cuffArc P a) q hθ

end Bolza.PaperSkeleton.BersDraft.CutMeshExistCircleSubdivision
