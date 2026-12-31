/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffDisjoint
import Bolza.ThinPartCellRadial
import Mathlib.Analysis.Convex.Topology

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffTopology

open Set Topology Model Geodesics
open CutMeshPolygonMarks CutMeshTriangleBoundary CutMeshExistBoundaryStrata
open CutMeshExistRefinedCuffArcs CutMeshExistRefinedCuffDisjoint
open ThinPartNativeHalfspaces ThinPartFanMeasure ThinPartFanTriangles ThinPartCellRadial
open CutTopologyCuffAxes CutTopologyCuffCylinder CutTopologyTruncation
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}
variable {A : CuffAxes c} {D : CuffCollars c} {o : ℍ}
variable {P : MarkedPolygonFamily A D o} {a : Fin 3 × Bool} {n : ℕ}

private theorem open_in_closed_spoke_image (p q : ℍ) :
    Subtype.val '' ((Subtype.val : spoke p q → ℍ) ⁻¹' openSpoke p q) = openSpoke p q := by
  apply image_preimage_eq_of_subset
  intro z hz
  have hs : z ∈ spoke p q := (spoke_mem_iff _ _ _).mpr (openSegment_subset_segment ℝ _ _ hz)
  exact ⟨⟨z, hs⟩, rfl⟩

theorem closure_openCuffSubedge (e : RefinedCuffEdge P a n) :
    closure (openCuffSubedge e) = closedCuffSubedge e := by
  let U := (Subtype.val : spoke (first e) (last e) → ℍ) ⁻¹' openSpoke (first e) (last e)
  have hnative : closure (openSpoke (first e) (last e)) = spoke (first e) (last e) := by
    unfold openSpoke
    rw [← coordinates_openMap.preimage_closure_eq_closure_preimage coordinates_continuous,
      closure_openSegment]
    ext z
    exact (spoke_mem_iff _ _ _).symm
  have hD (t : spoke (first e) (last e)) : t ∈ closure U := by
    have hval : IsInducing (Subtype.val : spoke (first e) (last e) → ℍ) := IsInducing.subtypeVal
    change t ∈ closure (Subtype.val ⁻¹' openSpoke (first e) (last e))
    rw [hval.closure_eq_preimage_closure_image, open_in_closed_spoke_image, hnative]
    exact t.property
  apply le_antisymm
  · apply closure_minimal (image_subset_range _ _) (closedCuffSubedge_compact e).isClosed
  · rintro _ ⟨t, rfl⟩
    exact image_closure_subset_closure_image (subedgeMap e).continuous ⟨t, hD t, rfl⟩

theorem openCuffSubedge_isPreconnected (e : RefinedCuffEdge P a n) :
    IsPreconnected (openCuffSubedge e) := by
  let U := (Subtype.val : spoke (first e) (last e) → ℍ) ⁻¹' openSpoke (first e) (last e)
  have hc : IsInducing (coordinates : ℍ → _) :=
    IsInducing.subtypeVal.comp coordinateHomeomorph.isInducing
  have he : coordinates '' openSpoke (first e) (last e) =
      openSegment ℝ (coordinates (first e)) (coordinates (last e)) := by
    apply le_antisymm
    · rintro _ ⟨z, hz, rfl⟩
      exact hz
    · intro z hz
      have hz' : z ∈ coordinates '' spoke (first e) (last e) := by
        rw [coordinates_spoke]
        exact openSegment_subset_segment ℝ _ _ hz
      obtain ⟨u, _, rfl⟩ := hz'
      exact ⟨u, hz, rfl⟩
  have hU : IsPreconnected U := by
    have hval : IsInducing (Subtype.val : spoke (first e) (last e) → ℍ) := IsInducing.subtypeVal
    apply hval.isPreconnected_image.mp
    change IsPreconnected (Subtype.val '' ((Subtype.val : spoke (first e) (last e) → ℍ) ⁻¹'
      openSpoke (first e) (last e)))
    rw [open_in_closed_spoke_image]
    apply hc.isPreconnected_image.mp
    rw [he]
    exact (convex_openSegment (𝕜 := ℝ) _ _).isPreconnected
  exact hU.image (subedgeMap e) (subedgeMap e).continuous.continuousOn

/-- The endpoint set on a signed cuff, taken from the actual native
subedges of the parent bases. -/
def refinedCuffVertices (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) : Set X.carrier :=
  range (fun e : RefinedCuffEdge P a n => subedgeMap e (startPoint e)) ∪
    range (fun e : RefinedCuffEdge P a n => subedgeMap e (endPoint e))

theorem refinedCuffVertices_finite (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :
    (refinedCuffVertices P a n).Finite := by
  letI edgesFinite := refinedCuffEdge_finite P a n
  exact (finite_range _).union (finite_range _)

theorem refinedCuffVertices_subset_boundary (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :
    refinedCuffVertices P a n ⊆ boundary D a := by
  rintro _ (⟨e, rfl⟩ | ⟨e, rfl⟩)
  · exact cuffBase_closed_subset_boundary P e.1
      (closedCuffSubedge_subset_base e (mem_range_self (startPoint e)))
  · exact cuffBase_closed_subset_boundary P e.1
      (closedCuffSubedge_subset_base e (mem_range_self (endPoint e)))

theorem refinedCuffVertices_disjoint (P : MarkedPolygonFamily A D o) (n : ℕ) :
    Pairwise (fun a b : Fin 3 × Bool => Disjoint (refinedCuffVertices P a n) (refinedCuffVertices P b n)) := by
  intro a b hab
  exact (boundary_pairwise_disjoint D hab).mono
    (refinedCuffVertices_subset_boundary P a n) (refinedCuffVertices_subset_boundary P b n)

theorem refinedCuffVertices_nonempty (P : MarkedPolygonFamily A D o) (a : Fin 3 × Bool) (n : ℕ) :
    (refinedCuffVertices P a n).Nonempty := by
  have hb : boundaryMap D a 0 ∈ boundary D a := mem_range_self _
  obtain ⟨e, _⟩ := mem_iUnion.mp ((closedCuffSubedges_cover P a n).symm.le hb)
  exact ⟨_, Or.inl (mem_range_self e)⟩

theorem openCuffSubedge_disjoint_vertices (e : RefinedCuffEdge P a n) :
    Disjoint (openCuffSubedge e) (refinedCuffVertices P a n) := by
  apply Set.disjoint_left.mpr
  rintro z hz (⟨f, rfl⟩ | ⟨f, rfl⟩)
  · by_cases h : e = f
    · subst f
      exact Set.disjoint_left.mp (openCuffSubedge_disjoint_own_ends e) hz (mem_insert _ _)
    · exact Set.disjoint_left.mp (openCuffSubedge_disjoint_other_closed h) hz (mem_range_self _)
  · by_cases h : e = f
    · subst f
      exact Set.disjoint_left.mp (openCuffSubedge_disjoint_own_ends e) hz
        (mem_insert_of_mem _ (mem_singleton _))
    · exact Set.disjoint_left.mp (openCuffSubedge_disjoint_other_closed h) hz (mem_range_self _)

theorem openCuffSubedge_relatively_open (e : RefinedCuffEdge P a n) :
    IsOpen (Subtype.val ⁻¹' openCuffSubedge e : Set (boundary D a)) := by
  letI edgesFinite := refinedCuffEdge_finite P a n
  let K := refinedCuffVertices P a n ∪
    ⋃ f : {f : RefinedCuffEdge P a n // f ≠ e}, closedCuffSubedge f.val
  have hK : IsClosed K :=
    (refinedCuffVertices_finite P a n).isClosed.union
      (isClosed_iUnion_of_finite fun f => (closedCuffSubedge_compact f.val).isClosed)
  have he : (Subtype.val ⁻¹' openCuffSubedge e : Set (boundary D a)) = (Subtype.val ⁻¹' K)ᶜ := by
    ext z
    change z.val ∈ openCuffSubedge e ↔ z.val ∉ K
    constructor
    · rintro hz (hv | hf)
      · exact Set.disjoint_left.mp (openCuffSubedge_disjoint_vertices e) hz hv
      · obtain ⟨f, hf⟩ := mem_iUnion.mp hf
        exact Set.disjoint_left.mp (openCuffSubedge_disjoint_other_closed f.property.symm) hz hf
    · intro hn
      obtain ⟨f, hf⟩ := mem_iUnion.mp ((closedCuffSubedges_cover P a n).symm.le z.property)
      by_cases he : f = e
      · subst f
        rcases (closedCuffSubedge_eq_union e).le hf with ho | hv
        · exact ho
        · simp only [mem_insert_iff, mem_singleton_iff] at hv
          rcases hv with hv | hv
          · exact (hn (Or.inl (Or.inl ⟨e, hv.symm⟩))).elim
          · exact (hn (Or.inl (Or.inr ⟨e, hv.symm⟩))).elim
      · exact (hn (Or.inr (mem_iUnion.mpr ⟨⟨f, he⟩, hf⟩))).elim
  rw [he]
  exact (hK.preimage continuous_subtypeVal).isOpen_compl

end Bolza.PaperSkeleton.BersDraft.CutMeshExistRefinedCuffTopology
