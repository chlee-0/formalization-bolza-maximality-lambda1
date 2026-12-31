/-
Copyright (c) 2026 Keunyoung Jeong and Chul-hee Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Keunyoung Jeong, Chul-hee Lee
-/
module

public import Bolza.PaperSkeleton.BersDraft.CutTopologyTraceEndpoints
public import Bolza.PaperSkeleton.BersDraft.CutTopologySynchronizedMarks
public import Bolza.PaperSkeleton.BersDraft.CutTopologyDirichletChambers
import Mathlib.Data.Set.Finite.Lattice
import Bolza.ThinPartFanTriangles

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace Bolza.PaperSkeleton.BersDraft.CutTopologySideEndpointMarks

open Set Topology Model Geodesics
open ThinPartNativeHalfspaces ThinPartBisectorMeasure ThinPartBisectorIntersections
open ThinPartCellSides ThinPartFanTriangles
open CutTopologyCuffAxes CutTopologyDirichletCuffs CutTopologyDirichletLines
open CutTopologyTraceEndpoints CutTopologySynchronizedMarks CutTopologyDirichletChambers
open scoped UpperHalfPlane

variable {X : Surface} {c : Fin 3 → SimpleGeodesic X}

/-- Marks on each closed side before sorting them along the side. -/
structure SideEndpointMarks (A : CuffAxes c) (x : ℍ) where
  marks : X.group → Set ℍ
  finite : ∀ g : X.group, (marks g).Finite
  subset : ∀ g : X.group, marks g ⊆ cellOverlap X.group x g
  junctions_mem : ∀ g : X.group, junctions X.group x ∩ cellOverlap X.group x g ⊆ marks g
  paired : ∀ g : X.group, (g : ℍ ≃ᵢ ℍ).symm '' marks g = marks g⁻¹
  traceEndpoints : ∀ (g : X.group) (p : CellWall A x),
    (cellOverlap X.group x g ∩ (wall p).carrier).Nonempty →
      ∃ u ∈ marks g, ∃ v ∈ marks g,
        coordinates '' (cellOverlap X.group x g ∩ (wall p).carrier) =
          segment ℝ (coordinates u) (coordinates v)

private theorem exists_trace_marks (A : CuffAxes c) (x : ℍ) (g : X.group) (p : CellWall A x) :
    ∃ S : Set ℍ, S.Finite ∧ S ⊆ cellOverlap X.group x g ∧
      ((cellOverlap X.group x g ∩ (wall p).carrier).Nonempty →
        ∃ u ∈ S, ∃ v ∈ S,
          coordinates '' (cellOverlap X.group x g ∩ (wall p).carrier) =
            segment ℝ (coordinates u) (coordinates v)) := by
  by_cases hn : (cellOverlap X.group x g ∩ (wall p).carrier).Nonempty
  · obtain ⟨u, hu, v, hv, he⟩ := side_trace_segment X x g (wall p) hn
    refine ⟨{u, v}, (finite_singleton v).insert u, ?_, fun _ => ⟨u, by simp, v, by simp, he⟩⟩
    intro z hz
    simp only [mem_insert_iff, mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact hu.1
    · exact hv.1
  · exact ⟨∅, finite_empty, empty_subset _, fun h => (hn h).elim⟩

/-- Marks from the wall endpoints and original junctions can be chosen
consistently across all side pairings. -/
theorem exists_sideEndpointMarks (A : CuffAxes c) (x : ℍ) : Nonempty (SideEndpointMarks A x) := by
  classical
  letI wallsFinite : Finite (CellWall A x) := (dirichlet_meetingCuffs_finite A x).to_subtype
  letI compactQuotient : CompactSpace (ThinPartEmbeddedCollar.Ambient X.group) :=
    X.quotient.symm.compactSpace
  choose S hfinite hsub hends using exists_trace_marks A x
  let seed (g : X.group) := (junctions X.group x ∩ cellOverlap X.group x g) ∪ ⋃ p, S g p
  have hseed (g : X.group) : (seed g).Finite :=
    ((junctions_finite X.group X.disjoint x).subset inter_subset_left).union
      (Set.finite_iUnion (hfinite g))
  have hsubset (g : X.group) : seed g ⊆ cellOverlap X.group x g :=
    union_subset inter_subset_right (iUnion_subset (hsub g))
  refine ⟨{
    marks := pairedMarks seed
    finite := pairedMarks_finite seed hseed
    subset := pairedMarks_subset x seed hsubset
    junctions_mem := by
      intro g z hz
      exact Or.inl (Or.inl hz)
    paired := pairedMarks_pair seed
    traceEndpoints := ?_ }⟩
  intro g p hn
  obtain ⟨u, hu, v, hv, he⟩ := hends g p hn
  exact ⟨u, Or.inl (Or.inr (mem_iUnion.mpr ⟨p, hu⟩)),
    v, Or.inl (Or.inr (mem_iUnion.mpr ⟨p, hv⟩)), he⟩

/-- The original endpoints are retained as marks on every genuine side. -/
theorem genuine_endpoints_marked (A : CuffAxes c) (x : ℍ) (M : SideEndpointMarks A x)
    [CompactSpace (ThinPartEmbeddedCollar.Ambient X.group)] (g : sides X.group x) :
    sideStart X.group X.disjoint x g ∈ M.marks g.val ∧
      sideEnd X.group X.disjoint x g ∈ M.marks g.val := by
  have h := M.junctions_mem g.val
  rw [(side_endpoints X.group X.disjoint x g).2.1] at h
  exact ⟨h (by simp), h (by simp)⟩

end Bolza.PaperSkeleton.BersDraft.CutTopologySideEndpointMarks
